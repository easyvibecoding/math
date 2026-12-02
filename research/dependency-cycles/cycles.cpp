#include <algorithm>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;
using Mask = std::vector<unsigned char>;
struct Edge { int from, to, edit = -1; };
struct Arc { int to, edit; };

struct CSR {
    std::vector<int> begin;
    std::vector<Arc> arcs;
    CSR(int n, const std::vector<Edge>& edges, bool reverse) : begin(n + 1), arcs(edges.size()) {
        for (const auto& e : edges) ++begin[(reverse ? e.to : e.from) + 1];
        std::partial_sum(begin.begin(), begin.end(), begin.begin());
        auto cursor = begin;
        for (const auto& e : edges) {
            int from = reverse ? e.to : e.from, to = reverse ? e.from : e.to;
            arcs[cursor[from]++] = {to, e.edit};
        }
    }
};

struct Graph {
    CSR out, in;
    int size;
    Graph(int n, const std::vector<Edge>& edges) : out(n, edges, false), in(n, edges, true), size(n) {}
};

struct Components {
    std::vector<int> id, size;
};

bool enabled(const Arc& edge, const Mask& active) {
    return edge.edit < 0 || active[edge.edit];
}

Components scc(const Graph& g, const Mask& active) {
    Mask visited(g.size);
    std::vector<int> order;
    order.reserve(g.size);
    std::vector<std::pair<int,int>> stack;
    for (int seed = 0; seed < g.size; ++seed) {
        if (visited[seed]) continue;
        visited[seed] = 1;
        stack.emplace_back(seed, g.out.begin[seed]);
        while (!stack.empty()) {
            auto& [v, cursor] = stack.back();
            if (cursor == g.out.begin[v + 1]) {
                order.push_back(v);
                stack.pop_back();
            } else {
                const auto arc = g.out.arcs[cursor++];
                if (enabled(arc, active) && !visited[arc.to]) {
                    visited[arc.to] = 1;
                    stack.emplace_back(arc.to, g.out.begin[arc.to]);
                }
            }
        }
    }
    Components labels{std::vector<int>(g.size, -1), {}};
    std::vector<int> work;
    for (auto seed = order.rbegin(); seed != order.rend(); ++seed) {
        if (labels.id[*seed] >= 0) continue;
        int id = static_cast<int>(labels.size.size());
        labels.size.push_back(0);
        labels.id[*seed] = id;
        work.push_back(*seed);
        while (!work.empty()) {
            int v = work.back();
            work.pop_back();
            ++labels.size.back();
            for (int i = g.in.begin[v]; i < g.in.begin[v + 1]; ++i) {
                const auto& arc = g.in.arcs[i];
                if (labels.id[arc.to] < 0 && enabled(arc, active)) {
                    labels.id[arc.to] = id;
                    work.push_back(arc.to);
                }
            }
        }
    }
    return labels;
}

class PathSearch {
    const CSR& out;
    std::vector<int> seen, stack;
    int stamp = 0;
public:
    explicit PathSearch(const Graph& graph) : out(graph.out), seen(graph.size) {}
    bool reachable(int from, int to, const Mask& active) {
        if (from == to) return true;
        ++stamp;
        stack.clear();
        stack.push_back(from);
        seen[from] = stamp;
        while (!stack.empty()) {
            int v = stack.back();
            stack.pop_back();
            for (int i = out.begin[v]; i < out.begin[v+1]; ++i) {
                const auto& arc = out.arcs[i];
                if (!enabled(arc, active) || seen[arc.to] == stamp) continue;
                if (arc.to == to) return true;
                seen[arc.to] = stamp;
                stack.push_back(arc.to);
            }
        }
        return false;
    }
};

struct Group {
    Graph graph;
    std::vector<Edge> edits;
    std::vector<std::uint64_t> rows;
    std::size_t words = 0;

    Group(int n, const std::vector<Edge>& arcs, std::vector<Edge> changes)
        : graph(n, arcs), edits(std::move(changes)) {}

    void index_returns() {
        words = (edits.size() + 63) / 64;
        rows.assign(edits.size() * words, 0);
        std::vector<std::uint64_t> reaches(graph.size);
        for (std::size_t block = 0; block < words; ++block) {
            std::fill(reaches.begin(), reaches.end(), 0);
            for (std::size_t j = 64 * block; j < std::min(64 * (block+1), edits.size()); ++j)
                reaches[edits[j].from] |= std::uint64_t{1} << (j % 64);
            // The fixed arcs point from a lower to a higher numbered vertex.
            for (int v = graph.size - 1; v >= 0; --v)
                for (int i = graph.out.begin[v]; i < graph.out.begin[v+1]; ++i)
                    if (graph.out.arcs[i].edit < 0) reaches[v] |= reaches[graph.out.arcs[i].to];
            for (std::size_t i = 0; i < edits.size(); ++i)
                rows[i * words + block] = reaches[edits[i].to];
        }
    }

    bool transition(int i, int j) const {
        return (rows[i * words + j / 64] >> (j % 64)) & 1;
    }
};

class Index {
    std::vector<int> group_id, slot;
    std::vector<Group> groups;

public:
    Index(const Graph& upper, const std::vector<Edge>& union_edges, const std::vector<Edge>& catalog)
        : group_id(catalog.size(), -1), slot(catalog.size(), -1) {
        const auto labels = scc(upper, Mask(catalog.size(), 1));
        std::vector<int> component_group(labels.size.size(), -1);
        std::vector<std::vector<Edge>> arcs, changes;
        std::vector<int> counts;
        for (const auto& e : catalog) {
            int comp = labels.id[e.from];
            if (comp != labels.id[e.to]) continue;
            if (component_group[comp] < 0) {
                component_group[comp] = static_cast<int>(counts.size());
                counts.push_back(0);
                arcs.emplace_back();
                changes.emplace_back();
            }
            group_id[e.edit] = component_group[comp];
        }
        std::vector<int> local(upper.size, -1);
        for (int i = 0; i < upper.size; ++i) {
            int group = component_group[labels.id[i]];
            if (group >= 0) local[i] = counts[group]++;
        }
        for (const auto& e : union_edges) {
            int group = component_group[labels.id[e.from]];
            if (group < 0 || labels.id[e.from] != labels.id[e.to]) continue;
            Edge relabeled{local[e.from], local[e.to], e.edit};
            arcs[group].push_back(relabeled);
            if (e.edit >= 0) {
                slot[e.edit] = static_cast<int>(changes[group].size());
                changes[group].push_back(relabeled);
            }
        }
        for (std::size_t group = 0; group < counts.size(); ++group)
            groups.emplace_back(counts[group], arcs[group], std::move(changes[group]));
    }

    void build() {
        for (auto& g : groups) g.index_returns();
    }

    enum Method { restricted_scc, paths, indexed };
    Mask solve(const std::vector<int>& selected, const Mask& active, Method method) const {
        Mask answer(active.size());
        std::vector<std::vector<int>> by_group(groups.size());
        for (int id : selected)
            if (group_id[id] >= 0) by_group[group_id[id]].push_back(slot[id]);
        for (std::size_t g = 0; g < groups.size(); ++g) {
            const auto& list = by_group[g];
            if (list.empty()) continue;
            const auto& group = groups[g];
            if (method == restricted_scc) {
                const auto result = scc(group.graph, active);
                for (int i : list) {
                    const auto& e = group.edits[i];
                    answer[e.edit] = result.id[e.from] == result.id[e.to];
                }
            } else if (method == paths) {
                PathSearch search(group.graph);
                for (int i : list) {
                    const auto& e = group.edits[i];
                    answer[e.edit] = search.reachable(e.to, e.from, active);
                }
            } else {
                std::vector<Edge> edges;
                int n = static_cast<int>(list.size());
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (group.transition(list[i], list[j])) edges.push_back({i,j});
                const auto label = scc(Graph(n, edges), {});
                for (int i = 0; i < n; ++i)
                    answer[group.edits[list[i]].edit] =
                        label.size[label.id[i]] >= 2 || group.transition(list[i], list[i]);
            }
        }
        return answer;
    }

    bool cyclic_alone(int edit) const {
        int g = group_id[edit], local = slot[edit];
        return g >= 0 && groups[g].transition(local, local);
    }

    void print_sizes() const {
        std::size_t vertices = 0, arcs = 0, relevant_edits = 0, bytes = 0;
        for (const auto& group : groups) {
            vertices += group.graph.size;
            arcs += group.graph.out.arcs.size();
            relevant_edits += group.edits.size();
            bytes += sizeof(std::uint64_t) * group.rows.size();
        }
        std::cout << "\"upper_components\":" << groups.size() << ",\"relevant_vertices\":" << vertices
                  << ",\"relevant_arcs\":" << arcs << ",\"relevant_edits\":" << relevant_edits
                  << ",\"index_bytes\":" << bytes;
    }
};

Mask full(const Graph& graph, const std::vector<Edge>& catalog,
          const std::vector<int>& selected, const Mask& active) {
    auto labels = scc(graph, active);
    Mask result(catalog.size());
    for (int i : selected) {
        const auto& e = catalog[i];
        result[i] = labels.id[e.from] == labels.id[e.to];
    }
    return result;
}

Mask make_mask(std::size_t size, const std::vector<int>& selected) {
    Mask active(size);
    for (int i : selected) active[i] = 1;
    return active;
}

int verify() {
    std::mt19937 rng(9917);
    int checked = 0;
    for (int trial = 0; trial < 200; ++trial) {
        int n = 1 + rng()%16;
        std::vector<Edge> edges, edits;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (rng()%4 == 0) edges.push_back({u,v});
        int k = 1 + rng()%24;
        for (int j = 0; j < k; ++j) {
            Edge e{static_cast<int>(rng()%n), static_cast<int>(rng()%n), j};
            edits.push_back(e);
            edges.push_back(e);
        }
        Graph graph(n, edges);
        Index index(graph, edges, edits);
        index.build();
        PathSearch oracle(graph);
        for (int q = 0; q < 16; ++q) {
            std::vector<int> selected;
            for (int i = 0; i < k; ++i) if (rng()%2 == 0) selected.push_back(i);
            const auto active = make_mask(edits.size(), selected);
            Mask expected(edits.size());
            for (int i : selected)
                expected[i] = oracle.reachable(edits[i].to, edits[i].from, active);
            if (expected != full(graph, edits, selected, active)) throw std::logic_error("SCC oracle mismatch");
            for (auto method : {Index::restricted_scc, Index::paths, Index::indexed})
                if (expected != index.solve(selected, active, method))
                    throw std::logic_error("catalog index mismatch");
            ++checked;
        }
    }
    return checked;
}

struct Input {
    int raw_vertices, vertices, internal;
    std::size_t raw_arcs;
    std::vector<Edge> edges;
};

Input read_snap(std::istream& in) {
    std::vector<Edge> edges;
    std::vector<int> ids;
    for (std::string line; std::getline(in, line);) {
        if (line.empty() || line[0] == '#') continue;
        int u, v;
        auto [first, error_u] = std::from_chars(line.data(), line.data() + line.size(), u);
        if (error_u != std::errc{}) throw std::runtime_error("unreadable source vertex");
        const char* end = line.data() + line.size();
        while (first < end && (*first == ' ' || *first == '\t')) ++first;
        auto [_, error_v] = std::from_chars(first, end, v);
        if (error_v != std::errc{} || u < 0 || v < 0) throw std::runtime_error("unreadable target vertex");
        ids.push_back(u);
        ids.push_back(v);
        edges.push_back({u,v});
    }
    if (edges.empty()) throw std::runtime_error("missing input graph");
    std::sort(ids.begin(), ids.end(), std::greater<>());
    ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
    // Use a compact reverse lookup for these integer-ID data sets.
    if (ids.front() > 50000000) throw std::runtime_error("ID outside the supported SNAP data range");
    std::vector<int> rank(static_cast<std::size_t>(ids.front()) + 1, -1);
    for (std::size_t i = 0; i < ids.size(); ++i) rank[ids[i]] = static_cast<int>(i);
    for (auto& edge : edges) {
        edge.from = rank[edge.from];
        edge.to = rank[edge.to];
    }
    const int raw_vertices = static_cast<int>(ids.size());
    const auto raw_arcs = edges.size();
    // The SCC quotient keeps every cross-component reachability relation, and
    // Kosaraju labels its components in forward topological order.
    const auto labels = scc(Graph(raw_vertices, edges), {});
    int internal = 0;
    for (auto& edge : edges) {
        edge.from = labels.id[edge.from];
        edge.to = labels.id[edge.to];
        if (edge.from == edge.to) ++internal;
        else if (edge.from > edge.to) throw std::logic_error("bad SCC order");
    }
    edges.erase(std::remove_if(edges.begin(), edges.end(), [](const Edge& e) { return e.from == e.to; }),
                edges.end());
    std::sort(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) {
        return std::pair{a.from,a.to} < std::pair{b.from,b.to};
    });
    edges.erase(std::unique(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) {
        return a.from == b.from && a.to == b.to;
    }), edges.end());
    return {raw_vertices, static_cast<int>(labels.size.size()), internal, raw_arcs, std::move(edges)};
}

struct Catalog {
    std::vector<Edge> edits;
    std::vector<std::pair<int,int>> paired;
};

Catalog choose_catalog(std::vector<Edge>& edges, int vertices, int count, std::mt19937& rng) {
    Catalog result;
    auto& catalog = result.edits;
    catalog.reserve(count);
    std::uniform_int_distribution<std::size_t> edge_pick(0, edges.size()-1);
    std::uniform_int_distribution<int> vertex(0, vertices-1);
    auto add = [&](int u, int v) {
        Edge e{u,v,static_cast<int>(catalog.size())};
        catalog.push_back(e);
        return e;
    };
    while (static_cast<int>(catalog.size()) < count / 4) {
        auto& e = edges[edge_pick(rng)];
        if (e.edit >= 0) continue;
        e = add(e.from, e.to);
    }
    const std::size_t originals = edges.size();
    while (static_cast<int>(catalog.size()) < count / 2) {
        const auto sponsor = edges[edge_pick(rng)];
        edges.push_back(add(sponsor.to, sponsor.from));
    }
    while (static_cast<int>(catalog.size()) + 1 < 3 * count / 4) {
        const Edge a = edges[edge_pick(rng)], b = edges[edge_pick(rng)];
        if (a.edit >= 0 || b.edit >= 0 || a.to == b.from || b.to == a.from) continue;
        const auto first = add(a.to, b.from), second = add(b.to, a.from);
        result.paired.emplace_back(first.edit, second.edit);
        edges.push_back(first);
        edges.push_back(second);
    }
    while (static_cast<int>(catalog.size()) < count) {
        edges.push_back(add(vertex(rng), vertex(rng)));
    }
    if (edges.size() != originals + catalog.size() - count/4) throw std::logic_error("catalog size mismatch");
    return result;
}

double milliseconds(Clock::time_point start) {
    return std::chrono::duration<double,std::milli>(Clock::now() - start).count();
}
double quantile(std::vector<double> samples, double p) {
    std::sort(samples.begin(), samples.end());
    return samples[static_cast<std::size_t>(p * (samples.size() - 1))];
}

int main(int argc, char** argv) try {
    const int checked = verify();
    if (argc == 1) {
        std::cout << "{\"small_oracle_queries\":" << checked << "}\n";
        return 0;
    }
    if (argc != 7) throw std::runtime_error("usage: cycles SNAP.txt CATALOG_SIZE ACTIVE_EDITS QUERIES SEED mixed|screened");
    std::ifstream in(argv[1]);
    auto input = read_snap(in);
    int k = std::stoi(argv[2]), active_count = std::stoi(argv[3]), queries = std::stoi(argv[4]);
    auto seed = static_cast<std::uint32_t>(std::stoul(argv[5]));
    const std::string mode(argv[6]);
    if (mode != "mixed" && mode != "screened") throw std::runtime_error("unknown workload");
    if (k < 4 || k > 4096 || static_cast<std::size_t>(k) > input.edges.size() ||
        active_count < 1 || active_count > k || queries < 1)
        throw std::runtime_error("invalid study workload");
    std::mt19937 rng(seed);
    auto in_edges = input.edges.size();
    const auto catalog = choose_catalog(input.edges, input.vertices, k, rng);
    const auto& edits = catalog.edits;
    auto start = Clock::now();
    Graph graph(input.vertices, input.edges);
    double shared_ms = milliseconds(start);
    start = Clock::now();
    Index index(graph, input.edges, edits);
    double components_ms = milliseconds(start);
    start = Clock::now();
    index.build();
    double index_ms = milliseconds(start);
    std::vector<std::vector<int>> workload;
    std::vector<int> order;
    for (int i = 0; i < k; ++i)
        if (mode == "mixed" || !index.cyclic_alone(i)) order.push_back(i);
    if (active_count > static_cast<int>(order.size())) throw std::runtime_error("too few eligible edits");
    std::vector<std::pair<int,int>> pairs;
    for (auto [e,f] : catalog.paired)
        if (!index.cyclic_alone(e) && !index.cyclic_alone(f)) pairs.emplace_back(e,f);
    for (int i = 0; i < queries; ++i) {
        std::shuffle(order.begin(), order.end(), rng);
        std::vector<int> query;
        if (mode == "screened" && i%2 == 0 && !pairs.empty() && active_count >= 2) {
            auto [e,f] = pairs[(i/2) % pairs.size()];
            query = {e,f};
        }
        for (int j : order) {
            if (static_cast<int>(query.size()) == active_count) break;
            if (std::find(query.begin(), query.end(), j) == query.end()) query.push_back(j);
        }
        workload.push_back(std::move(query));
    }
    std::vector<Mask> expected;
    std::vector<std::vector<double>> timings(4);
    int cyclic = 0, joint_edits = 0, joint_only_queries = 0;
    constexpr int trials = 4;
    for (int trial = -1; trial < trials; ++trial) {
        std::vector<int> methods{0,1,2,3};
        if (trial >= 0) std::rotate(methods.begin(), methods.begin() + trial, methods.end());
        for (int method : methods) {
            for (int i = 0; i < queries; ++i) {
                start = Clock::now();
                const auto active = make_mask(edits.size(), workload[i]);
                Mask answer;
                const bool forward = std::all_of(workload[i].begin(), workload[i].end(),
                    [&](int id) { return edits[id].from < edits[id].to; });
                if (forward) answer = Mask(edits.size());
                else if (method == 0) answer = full(graph, edits, workload[i], active);
                else answer = index.solve(workload[i], active, static_cast<Index::Method>(method-1));
                const double elapsed = milliseconds(start);
                if (method == 0 && trial == -1) {
                    bool has_cycle = false, single = false;
                    for (int edge : workload[i]) {
                        if (!answer[edge]) continue;
                        has_cycle = true;
                        if (index.cyclic_alone(edge)) single = true;
                        else ++joint_edits;
                    }
                    cyclic += has_cycle;
                    joint_only_queries += has_cycle && !single;
                    expected.push_back(std::move(answer));
                } else if (expected[i] != answer)
                    throw std::runtime_error("cycle diagnosis methods disagree");
                if (trial >= 0) timings[method].push_back(elapsed);
            }
        }
    }
    std::cout << std::fixed << std::setprecision(6)
              << "{\"vertices\":" << input.vertices << ",\"dag_arcs\":" << in_edges
              << ",\"source_vertices\":" << input.raw_vertices << ",\"source_arcs\":" << input.raw_arcs
              << ",\"arcs_internal_to_source_sccs\":" << input.internal
              << ",\"workload\":\"" << mode << "\",\"individually_safe_pairs\":" << pairs.size()
              << ",\"catalog\":" << k << ",\"active\":" << active_count << ",\"queries\":" << queries
              << ",\"seed\":" << seed << ",\"trials\":" << trials << ",\"small_oracle_queries\":" << checked
              << ",\"method_order\":\"one warmup, then cyclic rotations in listed method order\""
              << ",\"cyclic_queries\":" << cyclic << ",\"cooperative_culprits\":" << joint_edits
              << ",\"queries_with_only_cooperative_cycles\":" << joint_only_queries
              << ",\"shared_graph_ms\":" << shared_ms << ",\"upper_scc_ms\":" << components_ms
              << ",\"return_index_ms\":" << index_ms << ',';
    index.print_sizes();
    const char* names[] = {"whole_graph_scc","pruned_scc","pruned_path_search","indexed_edit_graph"};
    std::cout << ",\"methods\":{";
    for (std::size_t i = 0; i < timings.size(); ++i) {
        if (i) std::cout << ',';
        const double middle = quantile(timings[i], 0.5);
        std::vector<double> deviations;
        std::cout << '"' << names[i] << "\":{\"median_ms\":" << middle
                  << ",\"p90_ms\":" << quantile(timings[i],0.9) << ",\"samples_ms\":[";
        for (std::size_t j = 0; j < timings[i].size(); ++j) {
            if (j) std::cout << ',';
            std::cout << timings[i][j];
            deviations.push_back(std::abs(timings[i][j] - middle));
        }
        std::cout << "],\"mad_ms\":" << quantile(deviations,0.5) << '}';
    }
    std::cout << "}}\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
