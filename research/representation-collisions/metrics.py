#!/usr/bin/env python3
"""Compute exact population and support metrics for the collision examples."""

import json
from dataclasses import dataclass
from fractions import Fraction as Q


LABELS = (-1, 1)
FAILURE_THRESHOLD = Q(1)


@dataclass(frozen=True)
class Component:
    """A weighted uniform interval for one label, with a point mass if degenerate."""

    label: int
    lower: Q
    upper: Q
    mass: Q


def hidden(u):
    return max(Q(0), u + 3), Q(0)


def score(u):
    return hidden(u)[0] - 3


def classification_error(u, label):
    prediction = 1 if score(u) >= 0 else -1
    return prediction != label


def abs_failure(u, label):
    return abs(score(u) - label) >= FAILURE_THRESHOLD


def event_mass(components, event, cut_points):
    """Integrate a predicate that is constant between the specified cuts."""
    total = Q(0)
    for component in components:
        lower, upper = component.lower, component.upper
        if lower == upper:
            if event(lower, component.label):
                total += component.mass
            continue
        interior = sorted(cut for cut in cut_points(component.label) if lower < cut < upper)
        cuts = [lower, *interior, upper]
        length = sum(right - left for left, right in zip(cuts, cuts[1:])
                     if event((left + right) / 2, component.label))
        total += component.mass * length / (upper - lower)
    return total


def optimal_classification_error(components):
    """Integrate the smaller of the two label densities and add atom errors."""
    boundaries = sorted({endpoint for component in components
                         for endpoint in (component.lower, component.upper)})
    atomic = {component.lower for component in components if component.lower == component.upper}
    error = Q(0)
    for u in atomic:
        masses = [sum(component.mass for component in components
                      if component.label == label and component.lower == component.upper == u)
                  for label in LABELS]
        error += min(masses)
    for lower, upper in zip(boundaries, boundaries[1:]):
        midpoint = (lower + upper) / 2
        densities = [sum(component.mass / (component.upper - component.lower)
                         for component in components
                         if component.label == label and component.lower < midpoint < component.upper)
                     for label in LABELS]
        error += (upper - lower) * min(densities)
    return error


def support_gap(components):
    return min(
        max(Q(0), left.lower - right.upper, right.lower - left.upper)
        for left in components if left.label == -1
        for right in components if right.label == 1
    )


def measure(components):
    assert sum(component.mass for component in components) == 1
    # On this range, retaining sigma(u + 3) is equivalent to retaining u.
    assert all(-3 <= component.lower <= component.upper and component.mass > 0
               for component in components)
    gap = support_gap(components)
    return {
        "worst_abs_error": max(abs(score(endpoint) - component.label)
                               for component in components
                               for endpoint in (component.lower, component.upper)),
        "abs_failure_mass": event_mass(
            components, abs_failure,
            lambda label: (label - FAILURE_THRESHOLD, label + FAILURE_THRESHOLD),
        ),
        "fixed_classification_error": event_mass(components, classification_error, lambda _: (Q(0),)),
        "optimal_classification_error": optimal_classification_error(components),
        # A common representation forces a shared estimate for -1 and +1.
        # The midpoint zero attains worst loss one on each conflicting fiber.
        "optimal_worst_abs_error": Q(gap == 0),
        "support_collision": gap == 0,
        "cross_label_support_gap": gap,
    }


def uniform_law(radius):
    return tuple(Component(label, label - radius, label + radius, Q(1, 2))
                 for label in LABELS)


def uniform_results():
    results = []
    for radius in (Q(0), Q(99, 100), Q(1), Q(101, 100), Q(3, 2)):
        measured = measure(uniform_law(radius))
        tail = 1 - 1 / radius if radius > 1 else Q(0)
        assert measured == {
            "worst_abs_error": radius,
            "abs_failure_mass": tail,
            "fixed_classification_error": tail / 2,
            "optimal_classification_error": tail / 2,
            "optimal_worst_abs_error": Q(radius >= 1),
            "support_collision": radius >= 1,
            "cross_label_support_gap": max(Q(0), 2 - 2 * radius),
        }
        results.append({"radius": radius, **measured})
    return results


def overlap_law(theta):
    """Class priors are balanced and each class puts mass theta on the overlap."""
    return (
        Component(-1, Q(-5, 2), Q(-1, 2), (1 - theta) / 2),
        Component(-1, Q(-1, 2), Q(1, 2), theta / 2),
        Component(1, Q(-1, 2), Q(1, 2), theta / 2),
        Component(1, Q(1, 2), Q(5, 2), (1 - theta) / 2),
    )


def fixed_domain_results():
    results = []
    for theta in (Q(1, 100), Q(1, 2)):
        components = overlap_law(theta)
        assert {
            label: (min(c.lower for c in components if c.label == label),
                    max(c.upper for c in components if c.label == label))
            for label in LABELS
        } == {-1: (Q(-5, 2), Q(1, 2)), 1: (Q(-1, 2), Q(5, 2))}
        measured = measure(components)
        assert measured["worst_abs_error"] == Q(3, 2) and measured["optimal_worst_abs_error"] == 1
        assert measured["abs_failure_mass"] == theta / 2 + (1 - theta) / 4
        assert measured["fixed_classification_error"] == measured["optimal_classification_error"] == theta / 2
        results.append({"radius": Q(3, 2), "conditional_overlap_mass": theta, **measured})
    return results


def atomic_law(values, probabilities_positive):
    return tuple(
        Component(label, u, u, probability / len(values))
        for u, positive in zip(values, probabilities_positive, strict=True)
        for label, probability in ((-1, 1 - positive), (1, positive))
        if probability > 0
    )


def atomic_moments(components):
    mean_u = sum(component.mass * component.lower for component in components)
    mean_b = sum(component.mass * component.label for component in components)
    second_u = sum(component.mass * component.lower**2 for component in components)
    second_b = sum(component.mass * component.label**2 for component in components)
    cross = sum(component.mass * component.lower * component.label for component in components)
    covariance = cross - mean_u * mean_b
    correlation_squared = covariance**2 / ((second_u - mean_u**2) * (second_b - mean_b**2))
    return {
        "mean_u": mean_u, "mean_b": mean_b, "second_moment_u": second_u, "second_moment_b": second_b,
        "mean_u_times_b": cross, "covariance": covariance, "pearson_correlation_squared": correlation_squared,
    }


def matched_marginal_results():
    values = (Q(-2), Q(-1), Q(1), Q(2))
    experiments = (
        ("separated_labels", (Q(0), Q(1), Q(0), Q(1)), Q(2), Q(1), Q(1, 2), Q(0)),
        ("mixed_labels", (Q(1, 4), Q(1, 2), Q(1, 2), Q(3, 4)), Q(3), Q(3, 4), Q(3, 8), Q(3, 8)),
    )
    results = []
    for name, positive_probabilities, worst, failure_mass, fixed_error, optimal_error in experiments:
        components = atomic_law(values, positive_probabilities)
        assert all(sum(c.mass for c in components if c.lower == u) == Q(1, 4) for u in values)
        assert all(sum(c.mass for c in components if c.label == label) == Q(1, 2) for label in LABELS)
        moments = atomic_moments(components)
        assert moments == {
            "mean_u": 0, "mean_b": 0, "second_moment_u": Q(5, 2), "second_moment_b": 1,
            "mean_u_times_b": Q(1, 2), "covariance": Q(1, 2), "pearson_correlation_squared": Q(1, 10),
        }
        measured = measure(components)
        assert measured["worst_abs_error"] == worst and measured["abs_failure_mass"] == failure_mass
        assert measured["fixed_classification_error"] == fixed_error
        assert measured["optimal_classification_error"] == optimal_error
        assert measured["support_collision"] == (name == "mixed_labels")
        results.append({
            "name": name,
            "probability_positive_given_u": positive_probabilities,
            "moments": moments,
            **measured,
        })
    pure, mixed = (row["probability_positive_given_u"] for row in results)
    interpolated = []
    for fraction in (Q(1, 1000), Q(1, 2)):
        probabilities = tuple((1 - fraction) * a + fraction * b
                              for a, b in zip(pure, mixed, strict=True))
        components = atomic_law(values, probabilities)
        moments = atomic_moments(components)
        measured = measure(components)
        assert moments == results[0]["moments"]
        assert measured["support_collision"] and measured["optimal_worst_abs_error"] == 1
        assert measured["worst_abs_error"] == 3
        assert measured["optimal_classification_error"] == 3 * fraction / 8
        assert measured["fixed_classification_error"] == Q(1, 2) - fraction / 8
        interpolated.append({"mixed_law_weight": fraction, "moments": moments, **measured})
    return {"u_values": values, "marginal_mass_per_u": Q(1, 4),
            "label_prior_positive": Q(1, 2), "laws": results, "mixtures": interpolated}


def midpoint_sampling_result():
    radius = Q(101, 100)
    per_label = 10
    points = [(label - radius + 2 * radius * Q(2 * j + 1, 2 * per_label), label)
              for label in LABELS for j in range(per_label)]
    empirical_failure = Q(sum(abs_failure(u, label) for u, label in points), len(points))
    true_failure = measure(uniform_law(radius))["abs_failure_mass"]
    worst_sampled = max(abs(score(u) - label) for u, label in points)
    assert empirical_failure == 0 and true_failure == Q(1, 101) and worst_sampled == Q(909, 1000)
    return {"radius": radius, "midpoints_per_label": per_label,
            "empirical_abs_failure_mass": empirical_failure, "true_abs_failure_mass": true_failure,
            "largest_sampled_abs_error": worst_sampled}


def run():
    return {
        "absolute_failure_threshold": FAILURE_THRESHOLD,
        "failure_includes_equality": True,
        "classification_label_at_zero": 1,
        "uniform_radius": uniform_results(),
        "fixed_domain_reweighting": fixed_domain_results(),
        "matched_marginal_and_correlation": matched_marginal_results(),
        "midpoint_sampling": midpoint_sampling_result(),
    }


if __name__ == "__main__":
    print(json.dumps(run(), default=str, indent=2))
