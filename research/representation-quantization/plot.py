#!/usr/bin/env python3
"""Plot the saved errors, exact collision floor and nearest-label distances."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


COLORS = {"affine": "#15728d", "nonlinear": "#d06334", "floor": "#38393b"}


def x_coordinate(level):
    return 17 if level == "clipped" else int(level[1:])


def plot(results, destination):
    n = results["test_n"]
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                         "axes.spines.right": False, "pdf.fonttype": 42})
    figure, axes = plt.subplots(2, 3, figsize=(12, 5.5), sharex="col",
                                gridspec_kw={"height_ratios": [1.45, 1]})
    for column, (key, title) in enumerate((("native", "Native pooler · 128 dimensions"),
                                           ("pca4", "Fixed PCA · 4 dimensions"),
                                           ("pca2", "Fixed PCA · 2 dimensions"))):
        space = results["spaces"][key]
        error_axis, distance_axis = axes[:, column]
        head_sweep = [(name, row) for name, row in space["head_sweep"].items() if name != "raw"]
        xs = [x_coordinate(name) for name, _ in head_sweep]
        for method, name in (("affine", "Affine refit"), ("nonlinear", "Nonlinear refit")):
            error_axis.plot(xs, [100 * row["heads"][f"{method}_refit"]["errors"] / n
                                 for _, row in head_sweep],
                            label=name, color=COLORS[method], marker="o", markersize=3,
                            linewidth=1.4, alpha=0.95)
        floor = [("clipped", space["head_sweep"]["clipped"]["collision"]),
                 *space["collision_sweep"].items()]
        error_axis.plot([x_coordinate(name) for name, _ in floor],
                        [100 * row["error_floor"] / n for _, row in floor],
                        label="Collision floor", color=COLORS["floor"], linestyle="--", linewidth=1.4)
        for field, name, style in (("minimum", "Minimum", "--"), ("median", "Median", "-")):
            distance_axis.plot(xs, [row["cross_label_distance"][field] for _, row in head_sweep],
                               label=name, color="#6a488f" if field == "minimum" else "#467044",
                               linestyle=style, linewidth=1.3)
        first = space["highest_bit_depth_with_new_cross_label_collision"]
        detail = "No new collision" if first is None else f"First new collision at {first} bit" + ("" if first == 1 else "s")
        for axis in (error_axis, distance_axis):
            axis.set_xlim(17.4, 0.6)
            axis.set_xticks([17, 12, 8, 4, 1], ["FP", "12", "8", "4", "1"])
            axis.grid(axis="y", color="#dedfe1", linewidth=0.7)
            if first is not None:
                axis.axvline(first, color="#777a7e", linestyle=":", linewidth=1)
        error_axis.set_title(f"{title}\n{detail}", fontsize=10, loc="left")
        error_axis.set_ylim(-0.6, 23)
        distance_axis.set_ylim(bottom=0)
        distance_axis.set_xlabel("Bits per coordinate")
    axes[0, 0].set_ylabel("Test errors (%)")
    axes[1, 0].set_ylabel("Nearest opposite-label\nL2 distance")
    axes[0, 0].legend(frameon=False, fontsize=8, loc="center left")
    axes[1, 0].legend(frameon=False, fontsize=8, loc="center left")
    figure.subplots_adjust(top=0.88, bottom=0.10, left=0.084, right=0.99, wspace=0.28, hspace=0.23)
    figure.savefig(destination, metadata={"Title": "Frozen Tiny BERT precision sweep"})
    plt.close(figure)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    plot(json.loads(args.results.read_text()), args.destination)


if __name__ == "__main__":
    main()
