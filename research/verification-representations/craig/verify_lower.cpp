// Corner of each box is checked against both spectral boundaries by the
// same scalar predicate. The proof of the predicate is in lower-math.md.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#pragma STDC FENV_ACCESS ON

namespace {

struct Interval {
    double negative_lower, hi;
    Interval() : Interval(0.0) {}
    Interval(double point) : negative_lower(-point), hi(point) {}
    Interval(double negative_lower, double hi) : negative_lower(negative_lower), hi(hi) {}

    double lower() const { return -negative_lower; }
    double upper() const { return hi; }
};

Interval operator+(Interval a, Interval b) {
    return {a.negative_lower + b.negative_lower, a.hi + b.hi};
}

Interval operator-(Interval a, Interval b) {
    return {a.negative_lower + b.hi, a.hi + b.negative_lower};
}

Interval operator*(Interval a, Interval b) {
    const double al = a.lower(), bl = b.lower();
    if (al >= 0) {
        if (bl >= 0) return {-al * bl, a.hi * b.hi};
        if (b.hi <= 0) return {a.hi * b.negative_lower, al * b.hi};
        return {a.hi * b.negative_lower, a.hi * b.hi};
    }
    if (a.hi <= 0) {
        if (bl >= 0) return {a.negative_lower * b.hi, a.hi * bl};
        if (b.hi <= 0) return {-a.hi * b.hi, a.negative_lower * b.negative_lower};
        return {a.negative_lower * b.hi, a.negative_lower * b.negative_lower};
    }
    if (bl >= 0) return {a.negative_lower * b.hi, a.hi * b.hi};
    if (b.hi <= 0) return {a.hi * b.negative_lower, a.negative_lower * b.negative_lower};
    return {std::max(a.negative_lower * b.hi, a.hi * b.negative_lower),
            std::max(a.negative_lower * b.negative_lower, a.hi * b.hi)};
}

Interval operator/(Interval a, Interval positive) {
    const double lo = positive.lower(), hi = positive.upper();
    if (!(lo > 0)) throw std::runtime_error("nonpositive interval denominator");
    return {a.negative_lower / (a.negative_lower >= 0 ? lo : hi),
            a.hi / (a.hi >= 0 ? lo : hi)};
}

Interval square(Interval a) {
    const double lo = a.lower(), hi = a.upper();
    if (lo >= 0) return {-lo * lo, hi * hi};
    if (hi <= 0) return {-hi * hi, lo * lo};
    return {0, std::max(lo * lo, hi * hi)};
}

double square(double x) { return x * x; }
double lower(Interval a) { return a.lower(); }
double lower(double a) { return a; }
double upper(Interval a) { return a.upper(); }
double upper(double a) { return a; }

using Coordinates = std::array<int, 5>;
using Key = std::uint64_t;
constexpr Key s_mask = 511;
constexpr int s_ticks = 256;
constexpr int sine_ticks = 576;
constexpr double dyadic_scale = 0x1p-52;

Key key(Coordinates p) {
    std::sort(p.begin(), p.begin() + 4);
    Key n = 0;
    for (int j = 0; j < 4; ++j) n = (n << 7) | p[j];
    return (n << 9) | p[4];
}

Coordinates coordinates(Key n) {
    Coordinates p{};
    p[4] = static_cast<int>(n & s_mask);
    n >>= 9;
    for (int j = 3; j >= 0; --j) {
        p[j] = static_cast<int>(n & 127);
        n >>= 7;
    }
    return p;
}

Key corner(const Coordinates& box, int momentum_step, int s_step, int bits) {
    Coordinates p{};
    for (int j = 0; j < 4; ++j) p[j] = box[j] + momentum_step * ((bits >> j) & 1);
    p[4] = box[4] + s_step * ((bits >> 4) & 1);
    return key(p);
}

std::vector<Key> regular_grid(int momentum_count, int s_count, int p_step, int s_step) {
    std::vector<Key> grid;
    for (int i = 0; i < momentum_count; ++i)
        for (int j = i; j < momentum_count; ++j)
            for (int k = j; k < momentum_count; ++k)
                for (int l = k; l < momentum_count; ++l)
                    for (int s = 0; s < s_count; ++s)
                        grid.push_back(key({i*p_step, j*p_step, k*p_step, l*p_step, s*s_step}));
    return grid;
}

void sort_unique(std::vector<Key>& keys) {
    std::sort(keys.begin(), keys.end());
    keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
}

template <class Number>
struct Momentum {
    struct FineBlock {
        std::array<Number, 4> sine;
        Number norm_sine_squared;
        Number mass;
        Number weight;
    };

    std::array<FineBlock, 81> fine;
    std::array<Number, 5> c;
    Number K;

    void set(const Coordinates& p, const std::array<Number, sine_ticks>& sine_table) {
        std::array<std::array<Number, 3>, 4> fine_sine, fine_cosine, weight;
        for (int j = 0; j < 4; ++j) {
            for (int k = 0; k < 3; ++k) {
                int idx = p[j] + k * 192;
                fine_sine[j][k] = sine_table[idx];
                fine_cosine[j][k] = sine_table[(idx + 144) % sine_ticks];
                weight[j][k] = square((Number(1) + Number(2) * fine_cosine[j][k]) / Number(3));
            }
        }
        for (int i = 0; i < 81; ++i) {
            FineBlock& block = fine[i];
            block.mass = Number(3);
            block.norm_sine_squared = Number(0);
            block.weight = Number(1);
            int index = i;
            for (int j = 0; j < 4; ++j, index /= 3) {
                const int k = index % 3;
                block.sine[j] = fine_sine[j][k];
                block.norm_sine_squared = block.norm_sine_squared + square(block.sine[j]);
                block.mass = block.mass - fine_cosine[j][k];
                block.weight = block.weight * weight[j][k];
            }
        }
        c[4] = Number(2);
        K = Number(0);
        for (int j = 0; j < 4; ++j) {
            c[j] = sine_table[p[j] * 3];
            K = K + square(c[j]);
            c[4] = c[4] - sine_table[(p[j] * 3 + 144) % sine_ticks];
        }
        K = K + square(c[4]);
    }

    bool accepted(Number s, Number q, Number r_min, Number f_min, Number trace_min) const {
        const Number left = Number(1) - s, left_sq = square(left), q_sq = square(q);
        Number sum_inverse = Number(0);
        std::array<Number, 5> b{};
        for (int i = 1; i < 81; ++i) {
            const FineBlock& block = fine[i];
            const Number mass = left * block.mass + s;
            const Number r = left_sq * block.norm_sine_squared + square(mass) - q_sq;
            const Number factor = block.weight / r;
            sum_inverse = sum_inverse + factor;
            for (int j = 0; j < 4; ++j) b[j] = b[j] + factor * block.sine[j];
            b[4] = b[4] + factor * mass;
        }
        const Number a = q * sum_inverse;
        std::array<Number, 5> u;
        for (int j = 0; j < 4; ++j) {
            u[j] = left * fine[0].sine[j];
            b[j] = left * b[j];
        }
        u[4] = left * fine[0].mass + s;
        const Number r = left_sq * fine[0].norm_sine_squared + square(u[4]) - q_sq;
        const Number w = fine[0].weight;
        if (!(lower(r) > upper(r_min) || lower(a*r + w*q) > upper(trace_min))) return false;
        Number bc{}, bu{}, uc{}, bb{};
        for (int j = 0; j < 5; ++j) {
            bc = bc + b[j] * c[j];
            bu = bu + b[j] * u[j];
            uc = uc + u[j] * c[j];
            bb = bb + square(b[j]);
        }
        const Number ssK = square(s) * K;
        const Number F = r * (Number(1) + Number(2) * s * bc + ssK * (bb - square(a))) +
                         Number(2) * s * w * uc +
                         Number(2) * ssK * w * (bu - a*q) + ssK * square(w);
        return lower(F) > upper(f_min);
    }
};

template <class Number>
int verify(const std::array<Number, sine_ticks>& sine_table) {
    std::vector<Key> boxes = regular_grid(24, 64, 4, 4);
    const std::array<int, 3> q_numerators = {4840, 4590, 4524};
    const Number f_min = Number(1) / Number(10000);
    const Number r_min = Number(1) / Number(100000000);
    const Number trace_min = Number(1) / Number(100000);
    for (int stage = 0; stage < 3; ++stage) {
        const int p_step = 4 >> stage, s_step = 4 >> stage;
        const Number q = Number(q_numerators[stage]) / Number(10000);
        std::vector<Key> nodes;
        if (stage == 0) {
            nodes = regular_grid(25, 65, 4, 4);
        } else {
            nodes.reserve(32 * boxes.size());
            for (Key box : boxes) {
                const auto p = coordinates(box);
                for (int bits = 0; bits < 32; ++bits) nodes.push_back(corner(p, p_step, s_step, bits));
            }
            sort_unique(nodes);
        }
        std::unordered_map<Key, bool> checked;
        checked.reserve(nodes.size());
        Key previous_p = std::numeric_limits<Key>::max();
        Momentum<Number> momentum;
        std::size_t rejected_nodes = 0;
        for (Key node : nodes) {
            const Key p_id = node >> 9;
            if (previous_p != p_id) {
                momentum.set(coordinates(node), sine_table);
                previous_p = p_id;
            }
            const Number s = Number(static_cast<double>(node & s_mask) / s_ticks);
            const bool accepted = momentum.accepted(s, q, r_min, f_min, trace_min);
            checked.emplace(node, accepted);
            if (!accepted) ++rejected_nodes;
        }
        std::vector<Key> children;
        std::size_t rejected = 0;
        Key first_rejection = 0;
        for (Key box : boxes) {
            const auto p = coordinates(box);
            bool passed = true;
            for (int bits = 0; bits < 32; ++bits)
                passed &= checked.at(corner(p, p_step, s_step, bits));
            if (passed) continue;
            if (rejected++ == 0) first_rejection = box;
            if (stage < 2)
                for (int bits = 0; bits < 32; ++bits)
                    children.push_back(corner(p, p_step/2, s_step/2, bits));
        }
        sort_unique(children);
        std::cout << "{\"stage\":" << stage+1 << ",\"q_numerator_over_10000\":" << q_numerators[stage]
                  << ",\"boxes\":" << boxes.size() << ",\"unique_nodes\":" << nodes.size()
                  << ",\"rejected_nodes\":" << rejected_nodes << ",\"rejected_boxes\":" << rejected
                  << ",\"children_before_permutation_deduplication\":" << (stage < 2 ? 32*rejected : 0)
                  << ",\"children\":" << children.size();
        if (rejected != 0) {
            const auto box = coordinates(first_rejection);
            std::cout << ",\"first_rejected_box_lower_indices\":[" << box[0] << "," << box[1]
                      << "," << box[2] << "," << box[3] << "," << box[4] << "]";
        }
        std::cout << "}" << std::endl;
        if (stage == 2 && rejected) return 1;
        boxes = std::move(children);
    }
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    const bool floating = argc == 2 && std::string_view(argv[1]) == "--floating";
    if (argc > 1 && !floating) {
        std::cerr << "usage: verify_lower [--floating]\n";
        return 2;
    }
    try {
        if (!floating) {
            if (!std::numeric_limits<double>::is_iec559 || std::numeric_limits<double>::digits != 53 ||
                std::fesetround(FE_UPWARD) != 0) {
                throw std::runtime_error("IEEE binary64 with upward rounding is required");
            }
            volatile double one = 1.0, half_ulp = 0x1p-53;
            if ((one + half_ulp) != 0x1.0000000000001p+0 || (one - half_ulp/2) != 1.0)
                throw std::runtime_error("compiler did not honor upward rounding");
        }
        std::array<Interval, sine_ticks> enclosure;
        std::array<double, sine_ticks> midpoint;
        for (int j = 0; j < sine_ticks; ++j) {
            std::int64_t lo, hi;
            constexpr std::int64_t max_dyadic = std::int64_t(1) << 52;
            if (!(std::cin >> lo >> hi) || lo < -max_dyadic || hi > max_dyadic || lo > hi || hi-lo > 2)
                throw std::runtime_error("invalid dyadic sine enclosure");
            enclosure[j] = Interval(-lo * dyadic_scale, hi * dyadic_scale);
            midpoint[j] = (lo + hi) * (dyadic_scale / 2);
        }
        return floating ? verify(midpoint) : verify(enclosure);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
