#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <tuple>
#include <vector>

using Count = std::int64_t;
using Clock = std::chrono::steady_clock;
static_assert(sizeof(int) == 4, "the input format uses 32-bit integers");
constexpr std::size_t grid_budget = 16 * 1024 * 1024;
constexpr std::size_t block_budget = 32 * 1024 * 1024;

struct Query { int l0, r0, l1, r1; };
struct Data { std::vector<int> left, right; int keys; };
struct Result {
    std::vector<Count> answer;
    std::uint64_t work = 0;
    std::size_t cells = 0;
    bool available = true;
};

double elapsed_ms(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

class MovingJoin {
  public:
    explicit MovingJoin(const Data &data) : count{std::vector<int>(data.keys), std::vector<int>(data.keys)} {}
    void move(int side, const std::vector<int> &keys, int lo, int hi) {
        int &from = left[side], &to = right[side];
        moves += static_cast<std::uint64_t>(std::abs(from - lo)) + std::abs(to - hi);
        while (from > lo) change(side, keys[--from], 1);
        while (to < hi) change(side, keys[to++], 1);
        while (from < lo) change(side, keys[from++], -1);
        while (to > hi) change(side, keys[--to], -1);
    }
    Count result() const { return pairs; }
    std::uint64_t updates() const { return moves; }
  private:
    std::array<std::vector<int>, 2> count;
    std::array<int, 2> left{}, right{};
    Count pairs = 0;
    std::uint64_t moves = 0;
    void change(int side, int key, int delta) {
        pairs += delta * count[1 - side][key];
        count[side][key] += delta;
    }
};

Result direct(const Data &data, const std::vector<Query> &queries) {
    Result output;
    output.answer.reserve(queries.size());
    MovingJoin state(data);
    for (const Query &q : queries) {
        state.move(0, data.left, q.l0, q.r0);
        state.move(1, data.right, q.l1, q.r1);
        output.answer.push_back(state.result());
    }
    output.work = state.updates();
    return output;
}

Result ordered_corners(const Data &data, const std::vector<Query> &queries) {
    struct Corner { int x, y, query, sign; };
    std::vector<Corner> corners;
    corners.reserve(queries.size() * 4);
    const auto add = [&](int x, int y, int query, int sign) {
        if (x && y) corners.push_back({x, y, query, sign});
    };
    for (std::size_t i = 0; i < queries.size(); ++i) {
        auto [l0, r0, l1, r1] = queries[i];
        add(r0, r1, i, 1);
        add(r0, l1, i, -1);
        add(l0, r1, i, -1);
        add(l0, l1, i, 1);
    }
    const double grid_size = static_cast<double>(data.left.size()) * data.right.size();
    const int block = std::max(1, static_cast<int>(std::sqrt(grid_size / std::max(std::size_t{1}, corners.size()))));
    std::sort(corners.begin(), corners.end(), [&](const Corner &a, const Corner &b) {
        int ab = a.x / block, bb = b.x / block;
        if (ab != bb) return ab < bb;
        if (a.y != b.y) return ab % 2 ? a.y > b.y : a.y < b.y;
        return a.x < b.x;
    });
    Result output;
    output.answer.resize(queries.size());
    MovingJoin state(data);
    for (std::size_t i = 0; i < corners.size();) {
        int x = corners[i].x, y = corners[i].y;
        state.move(0, data.left, 0, x);
        state.move(1, data.right, 0, y);
        ++output.cells;
        do {
            output.answer[corners[i].query] += corners[i].sign * state.result();
            ++i;
        } while (i < corners.size() && x == corners[i].x && y == corners[i].y);
    }
    output.work = state.updates();
    return output;
}

std::vector<int> boundaries(const std::vector<Query> &queries, bool first) {
    std::vector<int> cuts;
    cuts.reserve(2 * queries.size());
    for (const auto &q : queries) {
        cuts.push_back(first ? q.l0 : q.l1);
        cuts.push_back(first ? q.r0 : q.r1);
    }
    std::sort(cuts.begin(), cuts.end());
    cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
    return cuts;
}

struct BinCount { int bin, count; };
std::vector<std::vector<BinCount>> histograms(const std::vector<int> &records,
                                             const std::vector<int> &cuts, int keys) {
    std::vector<std::vector<BinCount>> result(keys);
    for (int bin = 1; bin < static_cast<int>(cuts.size()); ++bin) {
        for (int i = cuts[bin - 1]; i < cuts[bin]; ++i) {
            auto &counts = result[records[i]];
            if (counts.empty() || counts.back().bin != bin) counts.push_back({bin, 1});
            else ++counts.back().count;
        }
    }
    return result;
}

class GridIndex {
  public:
    GridIndex(const Data &data, const std::vector<Query> &queries)
        : left(boundaries(queries, true)), right(boundaries(queries, false)),
          cell_count(left.size() * right.size()) {
        if (cell_count > grid_budget / sizeof(Count)) return;
        table.resize(cell_count);
        std::size_t bins = (left.size() + right.size() - 2) * data.keys;
        if (bins <= grid_budget / sizeof(int)) build_dense(data);
        else build_sparse(data);
        for (std::size_t i = 1; i < left.size(); ++i) {
            Count row_sum = 0;
            for (std::size_t j = 1; j < right.size(); ++j) {
                auto pos = i * right.size() + j;
                row_sum += table[pos];
                table[pos] = table[pos - right.size()] + row_sum;
            }
        }
    }

    Result run(const std::vector<Query> &queries) const {
        Result output;
        output.cells = cell_count;
        output.work = products;
        output.available = !table.empty();
        if (!output.available) return output;
        output.answer.reserve(queries.size());
        for (auto [l0, r0, l1, r1] : queries) {
            auto a0 = locate(left, l0) * right.size(), a1 = locate(left, r0) * right.size();
            auto b0 = locate(right, l1), b1 = locate(right, r1);
            output.answer.push_back(table[a1 + b1] - table[a0 + b1] - table[a1 + b0] + table[a0 + b0]);
        }
        return output;
    }

  private:
    std::vector<int> left, right;
    std::size_t cell_count;
    std::uint64_t products = 0;
    std::vector<Count> table;

    static std::size_t locate(const std::vector<int> &cuts, int point) {
        auto it = std::lower_bound(cuts.begin(), cuts.end(), point);
        if (it == cuts.end() || *it != point) throw std::invalid_argument("query uses a cutoff outside the index");
        return it - cuts.begin();
    }

    static std::vector<int> dense_counts(const std::vector<int> &records,
                                         const std::vector<int> &cuts, int keys) {
        auto bins = cuts.size() - 1;
        std::vector<int> counts(bins * keys);
        for (std::size_t bin = 0; bin < bins; ++bin) {
            for (int i = cuts[bin]; i < cuts[bin + 1]; ++i) {
                ++counts[static_cast<std::size_t>(records[i]) * bins + bin];
            }
        }
        return counts;
    }

    void build_dense(const Data &data) {
        auto a = dense_counts(data.left, left, data.keys), b = dense_counts(data.right, right, data.keys);
        auto left_bins = left.size() - 1, right_bins = right.size() - 1;
        if (left_bins == 0 || right_bins == 0) return;
        for (int key = 0; key < data.keys; ++key) {
            const auto *counts = b.data() + key * right_bins;
            for (std::size_t i = 0; i < left_bins; ++i) {
                Count weight = a[key * left_bins + i];
                if (!weight) continue;
                auto *row = table.data() + (i + 1) * right.size() + 1;
                for (std::size_t j = 0; j < right_bins; ++j) row[j] += weight * counts[j];
                products += right_bins;
            }
        }
    }

    void build_sparse(const Data &data) {
        auto a = histograms(data.left, left, data.keys);
        auto b = histograms(data.right, right, data.keys);
        for (int key = 0; key < data.keys; ++key) {
            products += a[key].size() * b[key].size();
            for (const auto &x : a[key]) {
                auto row = static_cast<std::size_t>(x.bin) * right.size();
                for (const auto &y : b[key]) table[row + y.bin] += static_cast<Count>(x.count) * y.count;
            }
        }
    }
};

Result compressed_grid(const Data &data, const std::vector<Query> &queries) {
    return GridIndex(data, queries).run(queries);
}

class BlockIndex {
  public:
    BlockIndex(const Data &data, int block) : data(data), block(block), left(data.keys), right(data.keys),
        prefix_left(build(data.left)), prefix_right(build(data.right)) {}

    Result run(const std::vector<Query> &queries) {
        Result output;
        output.answer.reserve(queries.size());
        for (const auto &q : queries) {
            fill(q.l0, q.r0, data.left, prefix_left, left);
            fill(q.l1, q.r1, data.right, prefix_right, right);
            Count dot = 0;
            for (int k = 0; k < data.keys; ++k) dot += static_cast<Count>(left[k]) * right[k];
            output.answer.push_back(dot);
        }
        return output;
    }
    std::size_t bytes() const { return (prefix_left.size() + prefix_right.size()) * sizeof(int); }
  private:
    const Data &data;
    int block;
    std::vector<int> left, right, prefix_left, prefix_right;

    std::vector<int> build(const std::vector<int> &rows) const {
        std::size_t blocks = rows.size() / block;
        std::size_t keys = data.keys;
        std::vector<int> result((blocks + 1) * keys);
        for (std::size_t bin = 1; bin <= blocks; ++bin) {
            auto dst = result.data() + bin * keys;
            std::copy_n(dst - keys, keys, dst);
            for (std::size_t i = (bin - 1) * block; i < bin * block; ++i) ++dst[rows[i]];
        }
        return result;
    }
    void fill(int l, int r, const std::vector<int> &rows, const std::vector<int> &prefix,
              std::vector<int> &out) const {
        auto lo = static_cast<std::size_t>(l / block) * data.keys;
        auto hi = static_cast<std::size_t>(r / block) * data.keys;
        for (int k = 0; k < data.keys; ++k) out[k] = prefix[hi + k] - prefix[lo + k];
        for (int i = l / block * block; i < l; ++i) --out[rows[i]];
        for (int i = r / block * block; i < r; ++i) ++out[rows[i]];
    }
};

int verify() {
    std::mt19937 rng(71235);
    int checks = 0;
    for (int trial = 0; trial < 140; ++trial) {
        const int n = rng() % 40, m = rng() % 40, keys = 1 + rng() % 19;
        Data data{std::vector<int>(n), std::vector<int>(m), keys};
        for (int &x : data.left) x = rng() % keys;
        for (int &x : data.right) x = rng() % keys;
        std::vector<Query> queries;
        std::vector<Count> expected;
        for (int i = 0; i < 18; ++i) {
            int a = rng() % (n + 1), b = rng() % (n + 1), c = rng() % (m + 1), d = rng() % (m + 1);
            Query q{std::min(a,b), std::max(a,b), std::min(c,d), std::max(c,d)};
            Count brute = 0;
            for (int l = q.l0; l < q.r0; ++l) {
                for (int r = q.l1; r < q.r1; ++r) brute += data.left[l] == data.right[r];
            }
            queries.push_back(q);
            expected.push_back(brute);
            ++checks;
        }
        BlockIndex index(data, 7);
        GridIndex fixed(data, queries);
        if (direct(data, queries).answer != expected || ordered_corners(data, queries).answer != expected
            || fixed.run(queries).answer != expected || index.run(queries).answer != expected) {
            throw std::runtime_error("a window join disagreed with the nested-loop oracle");
        }
        const auto a = boundaries(queries, true), b = boundaries(queries, false);
        Count outer = 0;
        for (int i = a.front(); i < a.back(); ++i) {
            for (int j = b.front(); j < b.back(); ++j) outer += data.left[i] == data.right[j];
        }
        if (fixed.run({{a.front(), a.back(), b.front(), b.back()}}).answer != std::vector<Count>{outer}) {
            throw std::runtime_error("the prepared grid failed on a new combination of known cutoffs");
        }
        ++checks;
    }
    return checks;
}

template <class T> void read(std::ifstream &input, T *dest, std::size_t size) {
    if (!input.read(reinterpret_cast<char *>(dest), sizeof(T) * size)) {
        throw std::runtime_error("truncated input");
    }
}

double median(std::vector<double> values) {
    std::sort(values.begin(), values.end());
    return (values[(values.size() - 1) / 2] + values[values.size() / 2]) / 2;
}

int main(int argc, char **argv) try {
    int checked = verify();
    if (argc == 1) {
        std::cout << "{\"nested_loop_queries\":" << checked << "}\n";
        return 0;
    }
    if (argc != 3 || std::endian::native != std::endian::little) {
        throw std::runtime_error("usage: join RECORDS.bin QUERIES.bin (little-endian input)");
    }
    std::ifstream input(argv[1], std::ios::binary);
    std::array<int, 3> header{};
    read(input, header.data(), header.size());
    auto [n, m, keys] = header;
    if (n < 0 || m < 0 || keys <= 0) throw std::runtime_error("invalid input sizes");
    Data data{std::vector<int>(n), std::vector<int>(m), keys};
    read(input, data.left.data(), n);
    read(input, data.right.data(), m);
    for (const auto *array : {&data.left, &data.right}) {
        if (std::any_of(array->begin(), array->end(), [keys](int id) { return id < 0 || id >= keys; })) {
            throw std::runtime_error("key code outside alphabet");
        }
    }
    std::ifstream qfile(argv[2], std::ios::binary);
    int qcount = 0;
    read(qfile, &qcount, 1);
    if (qcount <= 0) throw std::runtime_error("expected at least one query");
    std::vector<Query> queries;
    for (int i = 0; i < qcount; ++i) {
        std::array<int, 4> row{};
        read(qfile, row.data(), row.size());
        auto [a,b,c,d] = row;
        if (a < 0 || a > b || b > n || c < 0 || c > d || d > m) {
            throw std::runtime_error("window outside the input array");
        }
        queries.push_back({a,b,c,d});
    }
    auto slots = block_budget / (sizeof(int) * static_cast<std::size_t>(keys));
    if (slots < 3) throw std::runtime_error("key alphabet exceeds the block-prefix index budget");
    auto input_rows = static_cast<std::uint64_t>(n) + m;
    int block = std::max(64, 1 + static_cast<int>(input_rows / (slots - 2)));
    auto start = Clock::now();
    BlockIndex index(data, block);
    double block_setup = elapsed_ms(start);
    start = Clock::now();
    GridIndex grid(data, queries);
    double grid_setup = elapsed_ms(start);
    const auto expected = index.run(queries).answer;

    std::array<std::vector<double>, 5> samples;
    std::array<Result, 5> last;
    std::mt19937 rng(12287);
    for (int trial = 0; trial < 7; ++trial) {
        std::array order = {0, 1, 2, 3, 4};
        std::shuffle(order.begin(), order.end(), rng);
        for (int method : order) {
            start = Clock::now();
            if (method == 0) last[method] = direct(data, queries);
            else if (method == 1) last[method] = ordered_corners(data, queries);
            else if (method == 2) last[method] = compressed_grid(data, queries);
            else if (method == 3) last[method] = index.run(queries);
            else last[method] = grid.run(queries);
            samples[method].push_back(elapsed_ms(start));
            if (last[method].available && last[method].answer != expected) {
                throw std::runtime_error("the benchmark methods disagree");
            }
        }
    }
    constexpr std::array names = {"moving_windows", "ordered_corners", "compressed_grid", "block_prefix", "prepared_grid"};
    std::cout << std::fixed << std::setprecision(4)
              << "{\"left\":" << n << ",\"right\":" << m << ",\"keys\":" << keys
              << ",\"queries\":" << qcount << ",\"oracle_queries\":" << checked << ",\"trials\":7"
              << ",\"block\":" << block << ",\"block_bytes\":" << index.bytes()
              << ",\"block_setup_ms\":" << block_setup << ",\"grid_setup_ms\":" << grid_setup
              << ",\"grid_budget_bytes\":" << grid_budget << ",\"methods\":{";
    for (std::size_t i = 0; i < names.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '\"' << names[i] << "\":{\"median_ms\":";
        if (last[i].available) std::cout << median(samples[i]);
        else std::cout << "null";
        std::cout << ",\"work\":" << last[i].work << ",\"cells\":" << last[i].cells << '}';
    }
    std::cout << "},\"answers\":[";
    for (std::size_t i = 0; i < expected.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << expected[i];
    }
    std::cout << "]}\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
