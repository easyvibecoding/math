#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iterator>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;
constexpr int closed = std::numeric_limits<int>::max();

struct Edge {
    int u, v, w;
};
struct Range {
    int id, low, high;
    bool optional;
};
struct Item {
    int id, u, v, value;
};
using Weights = std::vector<int>;

bool earlier(const Item& a, const Item& b) {
    return std::tie(a.value, a.id) < std::tie(b.value, b.id);
}

class UnionFind {
    std::vector<int> parent;
public:
    explicit UnionFind(int n) : parent(n, -1) {}
    int root(int v) {
        int r = v;
        while (parent[r] >= 0) r = parent[r];
        while (v != r) {
            int next = parent[v];
            parent[v] = r;
            v = next;
        }
        return r;
    }
    bool join(int u, int v) {
        u = root(u);
        v = root(v);
        if (u == v) return false;
        if (parent[u] > parent[v]) std::swap(u, v);
        parent[u] += parent[v];
        parent[v] = u;
        return true;
    }
};

struct Result {
    std::int64_t weight;
    int components;
    bool operator==(const Result&) const = default;
};

double ms(Clock::time_point started) {
    return std::chrono::duration<double, std::milli>(Clock::now() - started).count();
}

Item as_item(const std::vector<Edge>& edges, int id, int value) {
    const auto& e = edges[id];
    return {id, e.u, e.v, value};
}

struct Prepared {
    int vertices = 0;
    std::int64_t fixed_weight = 0;
    std::vector<int> fixed;
    std::vector<int> fixed_slots;
    std::vector<Item> stable;
    std::vector<Item> edited;  // value is the index in the query's weight vector

    Result solve(const Weights& weights, std::vector<int>* selected = nullptr) const {
        if (selected) *selected = fixed;
        std::vector<Item> updated;
        updated.reserve(edited.size());
        for (auto edge : edited) {
            edge.value = weights[edge.value];
            if (edge.value != closed) updated.push_back(edge);
        }
        std::sort(updated.begin(), updated.end(), earlier);
        UnionFind forest(vertices);
        Result answer{fixed_weight, vertices};
        for (int i : fixed_slots) answer.weight += weights[i];
        auto visit = [&](const Item& edge) {
            if (forest.join(edge.u, edge.v)) {
                answer.weight += edge.value;
                --answer.components;
                if (selected) selected->push_back(edge.id);
            }
        };
        auto a = stable.begin(), b = updated.cbegin();
        while (a != stable.end() && b != updated.end()) {
            if (earlier(*a, *b)) visit(*a++);
            else visit(*b++);
        }
        for (; a != stable.end(); ++a) visit(*a);
        for (; b != updated.end(); ++b) visit(*b);
        return answer;
    }
};

class Study {
    int vertices;
    const std::vector<Edge>& edges;
    const std::vector<Range>& ranges;
    std::vector<int> slot;
    std::vector<Item> sorted_static;

    std::vector<Item> ordered(const Weights& w) const {
        std::vector<Item> changes;
        changes.reserve(ranges.size());
        for (std::size_t i = 0; i < ranges.size(); ++i)
            if (w[i] != closed) changes.push_back(as_item(edges, ranges[i].id, w[i]));
        std::sort(changes.begin(), changes.end(), earlier);
        std::vector<Item> order;
        order.reserve(sorted_static.size() + changes.size());
        std::merge(sorted_static.begin(), sorted_static.end(), changes.begin(), changes.end(),
                   std::back_inserter(order), earlier);
        return order;
    }

    std::vector<int> picks(const std::vector<Item>& order) const {
        UnionFind forest(vertices);
        std::vector<int> chosen;
        for (const auto& edge : order)
            if (forest.join(edge.u, edge.v)) chosen.push_back(edge.id);
        return chosen;
    }

    using Priority = std::pair<int, int>;

    std::vector<unsigned char> impossible_edits(const std::vector<Item>& upper) const {
        std::vector<Priority> checks;
        for (const auto& range : ranges) checks.emplace_back(range.low, range.id);
        std::sort(checks.begin(), checks.end());
        UnionFind before(vertices);
        auto edge = upper.begin();
        std::vector<unsigned char> impossible(ranges.size());
        for (auto key : checks) {
            while (edge != upper.end() && Priority{edge->value, edge->id} < key) {
                before.join(edge->u, edge->v);
                ++edge;
            }
            const auto& e = edges[key.second];
            impossible[slot[key.second]] = before.root(e.u) == before.root(e.v);
        }
        return impossible;
    }

    // The first non-tree edge to cover a tree edge gives its replacement key.
    std::vector<Priority> replacement_keys(const std::vector<Item>& lower,
                                            const std::vector<int>& chosen) const {
        std::vector<std::vector<std::pair<int,int>>> tree(vertices);
        std::vector<unsigned char> on_tree(edges.size());
        for (int id : chosen) {
            const auto& e = edges[id];
            on_tree[id] = 1;
            tree[e.u].emplace_back(e.v, id);
            tree[e.v].emplace_back(e.u, id);
        }
        std::vector<int> depth(vertices), parent(vertices, -1), parent_edge(vertices, -1);
        std::vector<int> work;
        for (int root = 0; root < vertices; ++root) {
            if (parent[root] >= 0) continue;
            parent[root] = root;
            work.push_back(root);
            while (!work.empty()) {
                int x = work.back();
                work.pop_back();
                for (auto [y, id] : tree[x]) {
                    if (parent[y] >= 0) continue;
                    parent[y] = x;
                    parent_edge[y] = id;
                    depth[y] = depth[x] + 1;
                    work.push_back(y);
                }
            }
        }
        std::vector<std::vector<int>> ancestors{parent};
        const auto levels = static_cast<unsigned>(std::bit_width(static_cast<unsigned>(vertices)));
        for (unsigned level = 1; level < levels; ++level) {
            const auto& prev = ancestors.back();
            std::vector<int> next(vertices);
            for (int v = 0; v < vertices; ++v) next[v] = prev[prev[v]];
            ancestors.push_back(std::move(next));
        }
        auto lca = [&](int u, int v) {
            if (depth[u] < depth[v]) std::swap(u, v);
            unsigned diff = depth[u] - depth[v];
            for (unsigned j = 0; diff != 0; ++j, diff >>= 1)
                if (diff & 1) u = ancestors[j][u];
            if (u == v) return u;
            for (unsigned j = levels; j-- > 0;) {
                if (ancestors[j][u] == ancestors[j][v]) continue;
                u = ancestors[j][u];
                v = ancestors[j][v];
            }
            return parent[u];
        };
        std::vector<int> next(vertices);
        std::iota(next.begin(), next.end(), 0);
        auto live = [&](int v) {
            while (next[v] != v) {
                next[v] = next[next[v]];
                v = next[v];
            }
            return v;
        };
        std::vector<Priority> replacement(edges.size(), {closed, closed});
        for (const auto& e : lower) {
            if (on_tree[e.id] || e.u == e.v) continue;
            int meet = lca(e.u, e.v);
            for (int end : {e.u, e.v}) {
                for (int v = live(end); depth[v] > depth[meet]; v = live(v)) {
                    replacement[parent_edge[v]] = {e.value, e.id};
                    next[v] = live(parent[v]);
                }
            }
        }
        return replacement;
    }

public:
    Study(int n, const std::vector<Edge>& input, const std::vector<Range>& catalog)
        : vertices(n), edges(input), ranges(catalog), slot(edges.size(), -1) {
        for (std::size_t i = 0; i < ranges.size(); ++i) slot[ranges[i].id] = static_cast<int>(i);
        for (std::size_t id = 0; id < edges.size(); ++id) {
            if (slot[id] < 0) sorted_static.push_back(as_item(edges, static_cast<int>(id), edges[id].w));
        }
        std::sort(sorted_static.begin(), sorted_static.end(), earlier);
    }

    Prepared merged() const {
        Prepared p;
        p.vertices = vertices;
        // Removing non-forest static edges is the usual sparse certificate.
        UnionFind forest(vertices);
        for (const auto& edge : sorted_static)
            if (forest.join(edge.u, edge.v)) p.stable.push_back(edge);
        for (std::size_t i = 0; i < ranges.size(); ++i)
            p.edited.push_back(as_item(edges, ranges[i].id, static_cast<int>(i)));
        return p;
    }

    Prepared certificate(bool intervals, bool classify_edits = false) const {
        Weights low(ranges.size()), high(ranges.size());
        for (std::size_t i = 0; i < ranges.size(); ++i) {
            low[i] = intervals ? ranges[i].low : std::numeric_limits<int>::min();
            high[i] = intervals && !ranges[i].optional ? ranges[i].high : closed;
        }
        const auto lower = ordered(low), upper = ordered(high);
        const auto lower_tree = picks(lower), upper_tree = picks(upper);
        std::vector<unsigned char> impossible(ranges.size()), forced(ranges.size());
        if (classify_edits) {
            impossible = impossible_edits(upper);
            const auto replace = replacement_keys(lower, lower_tree);
            for (int id : lower_tree) {
                int i = slot[id];
                if (i >= 0 && !ranges[i].optional && Priority{ranges[i].high, id} < replace[id])
                    forced[i] = 1;
            }
        }
        Prepared p;
        UnionFind forest(vertices);
        for (int id : lower_tree) {
            int i = slot[id];
            if (i >= 0 && !forced[i]) continue;
            const auto& edge = edges[id];
            if (!forest.join(edge.u, edge.v)) throw std::logic_error("fixed edges contain a cycle");
            if (i < 0) p.fixed_weight += edge.w;
            else p.fixed_slots.push_back(i);
            p.fixed.push_back(id);
        }
        // Only components touched by residual edges need a query-time DSU slot.
        std::vector<int> ids(vertices, -1);
        auto append = [&](std::vector<Item>& out, Item edge) {
            edge.u = forest.root(edge.u);
            edge.v = forest.root(edge.v);
            if (edge.u == edge.v) return;
            for (int v : {edge.u, edge.v})
                if (ids[v] < 0) ids[v] = p.vertices++;
            edge.u = ids[edge.u];
            edge.v = ids[edge.v];
            out.push_back(edge);
        };
        for (int id : upper_tree)
            if (slot[id] < 0) append(p.stable, as_item(edges, id, edges[id].w));
        for (std::size_t i = 0; i < ranges.size(); ++i)
            if (!impossible[i] && !forced[i])
                append(p.edited, as_item(edges, ranges[i].id, static_cast<int>(i)));
        // Count untouched components without putting them in the active graph.
        return p;
    }

    int components_after_fixed(const Prepared& p) const {
        return vertices - static_cast<int>(p.fixed.size());
    }

    Result reference(const Weights& w, std::vector<int>* selected = nullptr) const {
        std::vector<Item> candidates;
        for (std::size_t id = 0; id < edges.size(); ++id) {
            const int value = slot[id] < 0 ? edges[id].w : w[slot[id]];
            if (value != closed) candidates.push_back(as_item(edges, static_cast<int>(id), value));
        }
        std::sort(candidates.begin(), candidates.end(), earlier);
        UnionFind forest(vertices);
        Result answer{0, vertices};
        if (selected) selected->clear();
        for (const auto& edge : candidates) {
            if (forest.join(edge.u, edge.v)) {
                answer.weight += edge.value;
                --answer.components;
                if (selected) selected->push_back(edge.id);
            }
        }
        return answer;
    }
};

Result solve(const Study& study, const Prepared& p, const Weights& w,
             std::vector<int>* selected = nullptr) {
    Result answer = p.solve(w, selected);
    answer.components += study.components_after_fixed(p) - p.vertices;
    return answer;
}

Weights scenario(const std::vector<Range>& catalog, std::mt19937& rng) {
    Weights w;
    for (const auto& range : catalog) {
        if (range.optional && rng() % 2 == 0) w.push_back(closed);
        else w.push_back(std::uniform_int_distribution<int>(range.low, range.high)(rng));
    }
    return w;
}

int verify() {
    std::mt19937 rng(1493);
    int results = 0;
    for (int graph = 0; graph < 180; ++graph) {
        int n = 1 + rng() % 18;
        std::vector<Edge> edges;
        std::vector<Range> ranges;
        for (int i = 0, m = rng() % (3 * n + 1); i < m; ++i) {
            int w = static_cast<int>(rng() % 21) - 10;
            edges.push_back({static_cast<int>(rng() % n), static_cast<int>(rng() % n), w});
            if (rng() % 3 == 0) ranges.push_back({i, w - 4, w + 3, rng() % 4 == 0});
        }
        Study study(n, edges, ranges);
        std::vector<Prepared> methods{study.merged(), study.certificate(false), study.certificate(true),
                                      study.certificate(true, true)};
        // Independently check every editable-edge classification at its own
        // adverse and favorable corners, using full Kruskal on those graphs.
        for (std::size_t i = 0; i < ranges.size(); ++i) {
            Weights adverse, favorable;
            for (const auto& r : ranges) {
                adverse.push_back(r.low);
                favorable.push_back(r.optional ? closed : r.high);
            }
            const auto& r = ranges[i];
            adverse[i] = r.optional ? closed : r.high;
            favorable[i] = r.low;
            std::vector<int> selected;
            study.reference(adverse, &selected);
            const bool force = std::find(selected.begin(), selected.end(), r.id) != selected.end();
            study.reference(favorable, &selected);
            const bool possible = std::find(selected.begin(), selected.end(), r.id) != selected.end();
            const auto& certain = methods.back();
            const bool classified_force =
                std::find(certain.fixed.begin(), certain.fixed.end(), r.id) != certain.fixed.end();
            const bool retained = std::any_of(certain.edited.begin(), certain.edited.end(),
                [&](const Item& e) { return e.id == r.id; });
            if (force != classified_force || retained != (possible && !force))
                throw std::logic_error("edge status classification mismatch");
        }
        for (int trial = 0; trial < 16; ++trial) {
            auto w = scenario(ranges, rng);
            std::vector<int> expected, actual;
            const auto ref = study.reference(w, &expected);
            std::sort(expected.begin(), expected.end());
            for (const auto& method : methods) {
                const auto answer = solve(study, method, w, &actual);
                std::sort(actual.begin(), actual.end());
                if (answer != ref || actual != expected)
                    throw std::logic_error("forest certificate disagrees with full Kruskal");
            }
            ++results;
        }
    }
    return results;
}

std::pair<int, std::vector<Edge>> read_dimacs(std::istream& in) {
    int n = 0;
    std::vector<Edge> edges;
    for (std::string line; std::getline(in, line);) {
        if (line.empty()) continue;
        if (line[0] == 'p') {
            std::istringstream row(line);
            std::string p, sp;
            std::size_t arcs;
            if (!(row >> p >> sp >> n >> arcs) || sp != "sp" || n <= 0)
                throw std::runtime_error("bad DIMACS header");
            edges.reserve(arcs);
        } else if (line[0] == 'a') {
            std::istringstream row(line);
            char a;
            int u, v, w;
            if (!(row >> a >> u >> v >> w) || u < 1 || v < 1 || u > n || v > n ||
                w < 0 || w == closed) throw std::runtime_error("bad DIMACS arc");
            if (u != v) edges.push_back({std::min(u,v)-1, std::max(u,v)-1, w});
        }
    }
    if (n == 0 || edges.empty()) throw std::runtime_error("missing DIMACS graph");
    std::sort(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) {
        return std::tie(a.u,a.v,a.w) < std::tie(b.u,b.v,b.w);
    });
    edges.erase(std::unique(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) {
        return a.u == b.u && a.v == b.v;
    }), edges.end());
    return {n, std::move(edges)};
}

std::vector<Range> choose_catalog(const std::vector<Edge>& edges, int edits, int percent,
                                  int optional_per_hundred, std::mt19937& rng) {
    std::vector<int> shuffled(edges.size());
    std::iota(shuffled.begin(), shuffled.end(), 0);
    std::shuffle(shuffled.begin(), shuffled.end(), rng);
    std::vector<Range> catalog;
    for (int i = 0; i < edits; ++i) {
        const int id = shuffled[i], w = edges[id].w;
        auto width = std::max<std::int64_t>(1, static_cast<std::int64_t>(w) * percent / 100);
        catalog.push_back({id, static_cast<int>(std::max<std::int64_t>(0, w - width)),
            static_cast<int>(std::min<std::int64_t>(closed - 1, w + width)),
            rng() % 100 < static_cast<unsigned>(optional_per_hundred)});
    }
    return catalog;
}

struct Measurements {
    double setup_ms;
    std::vector<double> times;
};
double quantile(std::vector<double> x, double fraction) {
    std::sort(x.begin(), x.end());
    const double i = fraction * (x.size() - 1);
    const auto low = static_cast<std::size_t>(i);
    const auto high = std::min(low + 1, x.size() - 1);
    return x[low] + (i - low) * (x[high] - x[low]);
}

int main(int argc, char** argv) try {
    const int small = verify();
    if (argc == 1) {
        std::cout << "{\"reference_checked_scenarios\":" << small << "}\n";
        return 0;
    }
    if (argc != 7) throw std::runtime_error("usage: forest GRAPH.gr EDITS MAX_PERCENT OPTIONAL_PERCENT QUERIES SEED");
    std::ifstream in(argv[1]);
    auto [vertices, edges] = read_dimacs(in);
    const int edits = std::stoi(argv[2]), percent = std::stoi(argv[3]);
    const int optional = std::stoi(argv[4]), queries = std::stoi(argv[5]);
    const auto seed = static_cast<std::uint32_t>(std::stoul(argv[6]));
    if (edits < 1 || static_cast<std::size_t>(edits) > edges.size() || percent < 0 ||
        percent > 1000 || optional < 0 || optional > 100 || queries < 1)
        throw std::runtime_error("bad workload parameters");
    std::mt19937 rng(seed);
    auto catalog = choose_catalog(edges, edits, percent, optional, rng);
    std::vector<Weights> workload;
    for (int i = 0; i < queries; ++i) workload.push_back(scenario(catalog, rng));
    auto started = Clock::now();
    Study study(vertices, edges, catalog);
    const double shared_ms = ms(started);
    std::vector<Prepared> methods;
    std::vector<Measurements> stats;
    constexpr int method_count = 4;
    for (int method = 0; method < method_count; ++method) {
        started = Clock::now();
        methods.push_back(method == 0 ? study.merged() : study.certificate(method >= 2, method == 3));
        stats.push_back({ms(started), {}});
    }
    std::vector<Result> expected;
    for (const auto& w : workload) expected.push_back(solve(study, methods[0], w));
    // Full Kruskal checks including exact edge IDs on three actual variants.
    const int strong_checks = std::min(queries, 3);
    for (int j = 0; j < strong_checks; ++j) {
        std::vector<int> real, ids;
        const auto answer = study.reference(workload[j], &real);
        std::sort(real.begin(), real.end());
        for (const auto& method : methods) {
            if (solve(study, method, workload[j], &ids) != answer) throw std::logic_error("weight mismatch");
            std::sort(ids.begin(), ids.end());
            if (ids != real) throw std::logic_error("edge identity mismatch");
        }
    }
    constexpr int trials = 4;
    for (int trial = -1; trial < trials; ++trial) {
        std::vector<int> order{0, 1, 2, 3};
        if (trial >= 0) std::rotate(order.begin(), order.begin() + trial, order.end());
        for (int method : order) {
            for (int j = 0; j < queries; ++j) {
                started = Clock::now();
                const auto answer = solve(study, methods[method], workload[j]);
                const double elapsed = ms(started);
                if (answer != expected[j]) throw std::logic_error("scenario disagreement");
                if (trial >= 0) stats[method].times.push_back(elapsed);
            }
        }
    }
    std::cout << std::fixed << std::setprecision(6)
              << "{\"vertices\":" << vertices << ",\"edges\":" << edges.size()
              << ",\"catalog\":" << edits << ",\"max_percent\":" << percent
              << ",\"optional_percent\":" << optional << ",\"queries\":" << queries
              << ",\"trials\":" << trials << ",\"seed\":" << seed
              << ",\"method_order\":\"one warmup, then cyclic rotations in listed method order\""
              << ",\"full_kruskal_edge_identity_checks\":" << strong_checks
              << ",\"small_scenarios\":" << small << ",\"shared_sort_ms\":" << shared_ms
              << ",\"methods\":{";
    const char* names[] = {"stable_forest_merge", "unbounded_certificate", "static_ranges", "all_ranges"};
    for (int i = 0; i < method_count; ++i) {
        const auto& p = methods[i];
        const auto& s = stats[i];
        const double middle = quantile(s.times, 0.5);
        std::vector<double> deviations;
        if (i) std::cout << ',';
        std::cout << '"' << names[i] << "\":{\"setup_ms\":" << s.setup_ms
                  << ",\"fixed_edges\":" << p.fixed.size() << ",\"fixed_editable_edges\":" << p.fixed_slots.size() << ",\"active_vertices\":" << p.vertices
                  << ",\"stable_edges\":" << p.stable.size() << ",\"editable_edges\":" << p.edited.size()
                  << ",\"median_ms\":" << middle << ",\"p90_ms\":" << quantile(s.times, 0.9)
                  << ",\"samples_ms\":[";
        for (std::size_t j = 0; j < s.times.size(); ++j) {
            if (j) std::cout << ',';
            std::cout << s.times[j];
            deviations.push_back(std::abs(s.times[j] - middle));
        }
        std::cout << "],\"mad_ms\":" << quantile(deviations,0.5) << '}';
    }
    std::cout << "}}\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
