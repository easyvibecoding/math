#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <span>
#include <string_view>
#include <vector>

#include <edlib.h>
#include <rapidfuzz/distance/Levenshtein.hpp>

struct Edit {
    std::size_t a0, a1, b0, b1;
};

struct Stats {
    std::size_t cuts, tested_seeds, upper, local_bytes;
};

namespace {

using Text = std::string_view;
using Script = std::span<const Edit>;
constexpr std::size_t seed_length = 8;

int rapid(Text a, Text b, std::size_t bound = std::numeric_limits<std::size_t>::max()) {
    // Let this backend grow the initial band when the caller has no exact bound.
    const auto hint = std::min(bound, std::size_t{64});
    return static_cast<int>(rapidfuzz::levenshtein_distance(a, b, {1, 1, 1}, bound, hint));
}

int edlib(Text a, Text b, int bound) {
    if (a.empty() || b.empty()) return static_cast<int>(a.size() + b.size());
    const auto result = edlibAlign(a.data(), static_cast<int>(a.size()), b.data(),
                                    static_cast<int>(b.size()), edlibNewAlignConfig(
                                        bound, EDLIB_MODE_NW, EDLIB_TASK_DISTANCE, nullptr, 0));
    int value = result.status == EDLIB_STATUS_OK ? result.editDistance : -1;
    edlibFreeAlignResult(result);
    return value;
}

Text part(Text text, std::size_t lo, std::size_t hi) {
    return text.substr(lo, hi - lo);
}

std::vector<int> local_counts(Text a, Text b, Script edits, Stats& stats) {
    std::vector<int> values;
    values.reserve(edits.size());
    for (const auto& e : edits) {
        values.push_back(rapid(part(a, e.a0, e.a1), part(b, e.b0, e.b1)));
        stats.upper += values.back();
        stats.local_bytes += e.a1 - e.a0 + e.b1 - e.b0;
    }
    return values;
}

struct Drift {
    std::int64_t low, high;
};
Drift allowed_drift(std::size_t an, std::size_t bn, std::size_t upper) {
    const std::int64_t delta = static_cast<std::int64_t>(bn) - static_cast<std::int64_t>(an);
    const auto budget = static_cast<std::int64_t>(upper);
    return {-(budget - delta) / 2, (budget + delta) / 2};
}

bool unique_seed(Text a, Text b, std::size_t p, std::size_t aligned, Drift drift, Stats& stats) {
    ++stats.tested_seeds;
    const auto x = static_cast<std::int64_t>(p);
    const auto lo = std::max<std::int64_t>(0, x + drift.low);
    const auto hi = std::min<std::int64_t>(static_cast<std::int64_t>(b.size()) - static_cast<std::int64_t>(seed_length),
                                          x + drift.high);
    if (lo > hi) return false;
    const char* seed = a.data() + p;
    const char* end = b.data() + hi + 1;
    for (const char* probe = b.data() + lo; probe < end;) {
        const char* next = static_cast<const char*>(std::memchr(probe, seed[0], end - probe));
        if (next == nullptr) break;
        const auto start = static_cast<std::size_t>(next - b.data());
        if (start != aligned && std::memcmp(next, seed, seed_length) == 0) return false;
        probe = next + 1;
    }
    // The edit script's validated equal run supplies the match at 'aligned'.
    return true;
}

bool certify_run(Text a, Text b, std::size_t from, std::size_t to, std::size_t from_b,
           Drift drift, std::size_t needed, Stats& stats) {
    for (std::size_t p = from; to - p >= seed_length && needed <= (to - p) / seed_length;) {
        if (unique_seed(a, b, p, from_b + (p - from), drift, stats)) {
            if (--needed == 0) return true;
            p += seed_length;
        } else {
            ++p;
        }
    }
    return false;
}

int certified(Text a, Text b, Script edits, Stats& stats) {
    if (edits.empty()) return 0;
    const auto local = local_counts(a, b, edits, stats);
    const auto drift = allowed_drift(a.size(), b.size(), stats.upper);
    const std::size_t needed = stats.upper + 1;
    int answer = 0;
    std::size_t first = 0, group_bound = local[0];
    auto finish = [&](std::size_t last) {
        const auto& lo = edits[first];
        const auto& hi = edits[last];
        if (first == last) answer += local[first];
        else {
            stats.local_bytes += hi.a1 - lo.a0 + hi.b1 - lo.b0;
            answer += rapid(part(a, lo.a0, hi.a1), part(b, lo.b0, hi.b1), group_bound);
        }
    };

    for (std::size_t i = 1; i < edits.size(); ++i) {
        const auto& previous = edits[i-1];
        const auto& next = edits[i];
        // One forced hit suffices. Moving the split within the equal run only
        // adds or removes common prefixes and suffixes of the two subproblems.
        if (certify_run(a, b, previous.a1, next.a0, previous.b1, drift, needed, stats)) {
            finish(i - 1);
            ++stats.cuts;
            first = i;
            group_bound = 0;
        }
        group_bound += local[i];
    }
    finish(edits.size()-1);
    return answer;
}
} // namespace

// The caller supplies ordered edit ranges and validates the intervening equal runs.
extern "C" int distance_run(const char* a, std::size_t an, const char* b, std::size_t bn,
                            const Edit* source, std::size_t count, int method, int budget, Stats* stats) {
    try {
        Text x(a, an), y(b, bn);
        Script edits(source, count);
        *stats = {};
        if (method == 0) return edlib(x, y, -1);
        if (method == 1) return rapid(x, y);
        if (method == 2) return certified(x, y, edits, *stats);
        if (edits.empty()) return 0;
        Text p = part(x, edits.front().a0, edits.back().a1);
        Text q = part(y, edits.front().b0, edits.back().b1);
        if (method == 3) return edlib(p, q, budget);
        if (method == 4) return rapid(p, q, static_cast<std::size_t>(budget));
        return -1;
    } catch (...) {
        return -1;
    }
}
