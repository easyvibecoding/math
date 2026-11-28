#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <span>
#include <stdexcept>
#include <tuple>
#include <vector>

using Cost = std::int64_t;
constexpr Cost closed = Cost{1} << 60;
constexpr int landmarks = 4;
using Distances = std::array<int, landmarks>;
using Clock = std::chrono::steady_clock;

double milliseconds(Clock::time_point started) {
    return std::chrono::duration<double, std::milli>(Clock::now() - started).count();
}

struct Edge { int u, v, length; };
struct Arc { int v, edge; };
struct Patch { int edge, delay; };  // A negative delay closes this edge.
struct Query { int source, target; std::vector<Patch> patches; };

class Graph {
  public:
    Graph(int n, const std::vector<Edge> &edges, bool allow_extras = false)
        : offsets(n + 1), arcs(2 * edges.size()), weights(edges.size()), base(edges.size()),
          extra_head(allow_extras ? n : 0, -1) {
        for (const auto &edge : edges) {
            ++offsets[edge.u + 1];
            ++offsets[edge.v + 1];
        }
        std::partial_sum(offsets.begin(), offsets.end(), offsets.begin());
        auto cursor = offsets;
        for (std::size_t i = 0; i < edges.size(); ++i) {
            const auto &e = edges[i];
            arcs[cursor[e.u]++] = {e.v, static_cast<int>(i)};
            arcs[cursor[e.v]++] = {e.u, static_cast<int>(i)};
            weights[i] = base[i] = e.length;
        }
    }

    int size() const { return static_cast<int>(offsets.size()) - 1; }
    std::span<const Arc> row(int v) const {
        return std::span(arcs).subspan(offsets[v], offsets[v + 1] - offsets[v]);
    }
    template <class Visit> void for_arcs(int v, Visit visit) const {
        for (const Arc &a : row(v)) visit(a.v, weights[a.edge]);
        if (!extras.empty()) {
            for (int i = extra_head[v]; i >= 0; i = extras[i].next) {
                visit(extras[i].v, extras[i].weight);
            }
        }
    }
    void change(int edge, Cost weight) {
        weights[edge] = weight;
        touched_edges.push_back(edge);
    }
    void connect(int u, int v, Cost weight) {
        for (auto [from, to] : {std::pair{u, v}, std::pair{v, u}}) {
            touched_vertices.push_back(from);
            extras.push_back({to, weight, extra_head[from]});
            extra_head[from] = static_cast<int>(extras.size()) - 1;
        }
    }
    void clear_query() {
        for (int edge : touched_edges) weights[edge] = base[edge];
        touched_edges.clear();
        for (int v : touched_vertices) extra_head[v] = -1;
        touched_vertices.clear();
        extras.clear();
    }
    void apply(const std::vector<Patch> &patches) {
        clear_query();
        for (const Patch &p : patches) {
            change(p.edge, p.delay < 0 ? closed : base[p.edge] + p.delay);
        }
    }

  private:
    struct Extra { int v; Cost weight; int next; };
    std::vector<int> offsets;
    std::vector<Arc> arcs;
    std::vector<Cost> weights, base;
    std::vector<int> touched_edges, touched_vertices, extra_head;
    std::vector<Extra> extras;
};

// Landmark distances use the unchanged unit-length graph.
std::vector<Distances> landmark_table(const Graph &graph) {
    int n = graph.size();
    std::vector<Distances> table(n);
    std::vector<int> minimum(n, std::numeric_limits<int>::max());
    std::vector<int> queue;
    queue.reserve(n);
    int root = 0;
    for (int i = 0; i < landmarks; ++i) {
        for (auto &d : table) d[i] = -1;
        queue.clear();
        queue.push_back(root);
        table[root][i] = 0;
        for (std::size_t j = 0; j < queue.size(); ++j) {
            int v = queue[j];
            for (Arc arc : graph.row(v)) {
                if (table[arc.v][i] == -1) {
                    table[arc.v][i] = table[v][i] + 1;
                    queue.push_back(arc.v);
                }
            }
        }
        for (int v : queue) minimum[v] = std::min(minimum[v], table[v][i]);
        root = static_cast<int>(std::max_element(minimum.begin(), minimum.end()) - minimum.begin());
    }
    return table;
}

class CorridorMap {
  public:
    CorridorMap(const Graph &original, const std::vector<Edge> &edges)
        : retained(original.size(), -1), vertex_chain(original.size(), -1),
          vertex_position(original.size()), edge_chain(edges.size(), -1),
          edge_position(edges.size()) {
        for (int v = 0; v < original.size(); ++v) {
            if (original.row(v).size() != 2) retain(v);
        }
        for (int v : originals) {
            for (Arc arc : original.row(v)) {
                if (edge_chain[arc.edge] < 0) trace(original, v, arc);
            }
        }
        // All edges left unvisited belong to components consisting of a cycle.
        for (std::size_t e = 0; e < edges.size(); ++e) {
            if (edge_chain[e] >= 0) continue;
            retain(edges[e].u);
            trace(original, edges[e].u, {edges[e].v, static_cast<int>(e)});
        }
    }

    int retained_count() const { return static_cast<int>(originals.size()); }
    int corridor_count() const { return static_cast<int>(chains.size()); }
    Graph graph() const { return Graph(retained_count() + 2, chains, true); }
    std::vector<Distances> landmarks_for(const std::vector<Distances> &full) const {
        std::vector<Distances> table;
        table.reserve(originals.size() + 2);
        for (int v : originals) table.push_back(full[v]);
        table.resize(originals.size() + 2);
        return table;
    }

    std::pair<int, int> prepare(Graph &graph, const Query &query,
                                const std::vector<Distances> &full,
                                std::vector<Distances> &compressed) const {
        graph.clear_query();
        std::vector<Event> events;
        events.reserve(query.patches.size() + 2);
        for (const Patch &patch : query.patches) {
            events.push_back({edge_chain[patch.edge], edge_position[patch.edge], -1, patch.delay});
        }
        const auto terminal = [&](int v, int slot) {
            if (retained[v] >= 0) return retained[v];
            int index = retained_count() + slot;
            compressed[index] = full[v];
            events.push_back({vertex_chain[v], vertex_position[v], index, 0});
            return index;
        };
        int source = terminal(query.source, 0);
        int target = query.source == query.target ? source : terminal(query.target, 1);
        std::sort(events.begin(), events.end(), [](const Event &a, const Event &b) {
            return std::tuple{a.chain, a.position, a.terminal < 0}
                   < std::tuple{b.chain, b.position, b.terminal < 0};
        });
        for (std::size_t i = 0; i < events.size();) {
            int id = events[i].chain;
            const Edge &chain = chains[id];
            int position = 0, from = chain.u;
            Cost delay = 0;
            bool split = false, blocked = false;
            for (; i < events.size() && events[i].chain == id; ++i) {
                const Event &event = events[i];
                if (event.terminal < 0) {
                    if (event.delay < 0) blocked = true;
                    else delay += event.delay;
                } else {
                    if (!blocked) graph.connect(from, event.terminal, event.position - position + delay);
                    from = event.terminal;
                    position = event.position;
                    delay = 0;
                    blocked = false;
                    split = true;
                }
            }
            if (split) {
                graph.change(id, closed);
                if (!blocked) graph.connect(from, chain.v, chain.length - position + delay);
            } else {
                graph.change(id, blocked ? closed : chain.length + delay);
            }
        }
        return {source, target};
    }

  private:
    struct Event { int chain, position, terminal, delay; };
    std::vector<int> retained, vertex_chain, vertex_position, edge_chain, edge_position, originals;
    std::vector<Edge> chains;

    void retain(int v) {
        retained[v] = static_cast<int>(originals.size());
        originals.push_back(v);
    }
    void trace(const Graph &graph, int start, Arc next) {
        int id = static_cast<int>(chains.size()), position = 0;
        while (true) {
            edge_chain[next.edge] = id;
            edge_position[next.edge] = position++;
            int current = next.v;
            if (retained[current] >= 0) {
                chains.push_back({retained[start], retained[current], position});
                return;
            }
            vertex_chain[current] = id;
            vertex_position[current] = position;
            auto row = graph.row(current);
            next = row[row[0].edge == next.edge ? 1 : 0];
        }
    }
};

struct Entry { Cost key, distance; int v; };
bool later(const Entry &a, const Entry &b) {
    if (a.key != b.key) return a.key > b.key;
    return a.distance < b.distance;
}

class Frontier {
  public:
    explicit Frontier(int size) : distance(size), mark(size) {}
    void clear() {
        if (++generation == 0) {
            std::fill(mark.begin(), mark.end(), 0);
            ++generation;
        }
        heap.clear();
    }
    Cost get(int v) const { return mark[v] == generation ? distance[v] : closed; }
    void push(Entry entry) {
        mark[entry.v] = generation;
        distance[entry.v] = entry.distance;
        heap.push_back(entry);
        std::push_heap(heap.begin(), heap.end(), later);
    }
    Cost minimum() {
        while (!heap.empty() && heap.front().distance != get(heap.front().v)) pop();
        return heap.empty() ? closed : heap.front().key;
    }
    Entry pop() {
        std::pop_heap(heap.begin(), heap.end(), later);
        Entry entry = heap.back();
        heap.pop_back();
        return entry;
    }
  private:
    std::vector<Cost> distance;
    std::vector<std::uint32_t> mark;
    std::uint32_t generation = 0;
    std::vector<Entry> heap;
};

struct Answer { Cost distance; int settled; };

class Router {
  public:
    explicit Router(int size) : forward(size), backward(size) {}
    Answer solve(const Graph &graph, int source, int target,
                 const std::vector<Distances> &table, bool use_alt) {
        if (source == target) return {0, 0};
        const auto potential = [&](int v) -> Cost {
            if (!use_alt) return 0;
            int to_source = 0, to_target = 0;
            for (int i = 0; i < landmarks; ++i) {
                if (table[v][i] < 0) continue;
                if (table[source][i] >= 0) {
                    to_source = std::max(to_source, std::abs(table[v][i] - table[source][i]));
                }
                if (table[target][i] >= 0) {
                    to_target = std::max(to_target, std::abs(table[v][i] - table[target][i]));
                }
            }
            return to_target - to_source;
        };
        Cost ps = potential(source), pt = potential(target);
        forward.clear();
        backward.clear();
        forward.push({0, 0, source});
        backward.push({0, 0, target});
        Cost best = closed;
        int settled = 0;
        while (true) {
            Cost f = forward.minimum(), b = backward.minimum();
            if (f == closed || b == closed || (best != closed && f + b >= 2 * best + pt - ps)) break;
            bool reversed = b < f;
            auto &side = reversed ? backward : forward;
            auto &other = reversed ? forward : backward;
            Entry top = side.pop();
            ++settled;
            graph.for_arcs(top.v, [&](int v, Cost weight) {
                if (weight == closed) return;
                Cost distance = top.distance + weight;
                if (distance >= side.get(v)) return;
                Cost pv = potential(v);
                Cost key = 2 * distance + (reversed ? pt - pv : pv - ps);
                side.push({key, distance, v});
                best = std::min(best, distance + other.get(v));
            });
        }
        return {best, settled};
    }
  private:
    Frontier forward, backward;
};

struct Timing {
    std::vector<double> microseconds;
    std::vector<int> settled;
};

class Study {
  public:
    Study(int n, const std::vector<Edge> &edges)
        : edge_count(static_cast<int>(edges.size())), original(n, edges),
          full_landmarks(landmark_table(original)), full_index_ms(milliseconds(started)),
          lanes(original, edges), reduced(lanes.graph()),
          reduced_landmarks(lanes.landmarks_for(full_landmarks)),
          corridor_index_ms(milliseconds(started) - full_index_ms),
          full_router(n), reduced_router(reduced.size()) {}

    Answer run(int method, const Query &query) {
        if (method == 2) {
            auto [s, t] = lanes.prepare(reduced, query, full_landmarks, reduced_landmarks);
            return reduced_router.solve(reduced, s, t, reduced_landmarks, true);
        }
        original.apply(query.patches);
        return full_router.solve(original, query.source, query.target, full_landmarks, method == 1);
    }
    std::vector<Query> queries(int count, int changes, std::uint32_t seed) const {
        std::mt19937 rng(seed);
        std::uniform_int_distribution<int> vertices(0, original.size() - 1);
        std::uniform_int_distribution<int> edges(0, std::max(0, edge_count - 1));
        std::vector<Query> result;
        for (int i = 0; i < count; ++i) {
            Query query{vertices(rng), vertices(rng), {}};
            auto row = original.row(query.source);
            if (changes && !row.empty()) {
                query.patches.push_back({row[rng() % row.size()].edge, -1});
            }
            while (static_cast<int>(query.patches.size()) < changes) {
                int edge = edges(rng);
                if (std::any_of(query.patches.begin(), query.patches.end(),
                                [&](const Patch &p) { return p.edge == edge; })) continue;
                query.patches.push_back({edge, rng() % 4 == 0 ? -1 : 1 + static_cast<int>(rng() % 25)});
            }
            result.push_back(std::move(query));
        }
        return result;
    }
    const CorridorMap &compression() const { return lanes; }
    double base_index_time() const { return full_index_ms; }
    double corridor_index_time() const { return corridor_index_ms; }

  private:
    Clock::time_point started = Clock::now();
    int edge_count;
    Graph original;
    std::vector<Distances> full_landmarks;
    double full_index_ms;
    CorridorMap lanes;
    Graph reduced;
    std::vector<Distances> reduced_landmarks;
    double corridor_index_ms;
    Router full_router, reduced_router;
};

Cost brute(int n, const std::vector<Edge> &edges, const Query &query) {
    std::vector<Cost> weights(edges.size(), 1), distance(n, closed);
    for (const auto &p : query.patches) weights[p.edge] = p.delay < 0 ? closed : 1 + p.delay;
    distance[query.source] = 0;
    for (int round = 0; round < n - 1; ++round) {
        auto next = distance;
        for (std::size_t i = 0; i < edges.size(); ++i) {
            auto [u, v, _] = edges[i];
            next[u] = std::min(next[u], distance[v] + weights[i]);
            next[v] = std::min(next[v], distance[u] + weights[i]);
        }
        distance.swap(next);
    }
    return distance[query.target];
}

int verify() {
    std::mt19937 rng(41785);
    int checks = 0;
    for (int trial = 0; trial < 140; ++trial) {
        int n = 5 + static_cast<int>(rng() % 17);
        std::vector<Edge> edges;
        if (trial == 0 || trial == 1) {
            for (int i = 1; i < n; ++i) edges.push_back({i - 1, i, 1});
            if (trial == 1) edges.push_back({n - 1, 0, 1});
        } else {
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (rng() % 100 < 13) edges.push_back({u, v, 1});
                }
            }
        }
        Study study(n, edges);
        for (const Query &query : study.queries(12, std::min(5, static_cast<int>(edges.size())), rng())) {
            Cost expected = brute(n, edges, query);
            for (int method = 0; method < 3; ++method) {
                if (study.run(method, query).distance != expected) {
                    throw std::runtime_error("an overlay solve disagreed with the shortest path reference");
                }
            }
            ++checks;
        }
    }
    return checks;
}

template <class T> double percentile(std::vector<T> values, double fraction) {
    std::sort(values.begin(), values.end());
    double position = fraction * (values.size() - 1);
    auto left = static_cast<std::size_t>(position);
    auto right = static_cast<std::size_t>(std::ceil(position));
    return values[left] + (position - left) * (values[right] - values[left]);
}

void benchmark(Study &study, int count, int changes, std::uint32_t seed) {
    auto workload = study.queries(count, changes, seed);
    std::array<Timing, 3> results;
    std::mt19937 rng(7351);
    for (int trial = 0; trial < 3; ++trial) {
        std::array order = {0, 1, 2};
        std::shuffle(order.begin(), order.end(), rng);
        std::vector<Cost> expected(workload.size());
        for (int method : order) {
            for (int i = 0; i < 4; ++i) study.run(method, workload[i % count]);
            for (std::size_t i = 0; i < workload.size(); ++i) {
                const auto start = Clock::now();
                const auto result = study.run(method, workload[i]);
                const double us = std::chrono::duration<double, std::micro>(Clock::now() - start).count();
                results[method].microseconds.push_back(us);
                results[method].settled.push_back(result.settled);
                if (method == order[0]) expected[i] = result.distance;
                else if (result.distance != expected[i]) throw std::runtime_error("road queries disagree");
            }
        }
    }
    const std::array names = {"original_bidirectional", "original_alt", "corridor_alt"};
    std::cout << "{\"max_patches\":" << changes << ",\"methods\":{";
    for (int i = 0; i < 3; ++i) {
        if (i) std::cout << ',';
        std::cout << '\"' << names[i] << "\":{\"median_us\":" << percentile(results[i].microseconds, .5)
                  << ",\"p90_us\":" << percentile(results[i].microseconds, .9)
                  << ",\"median_popped\":" << percentile(results[i].settled, .5) << '}';
    }
    std::cout << "}}";
}

int main(int argc, char **argv) try {
    int checks = verify();
    if (argc == 1) {
        std::cout << "{\"brute_force_queries\":" << checks << "}\n";
        return 0;
    }
    if (argc != 4 || std::endian::native != std::endian::little) {
        throw std::runtime_error("usage: route GRAPH.bin QUERIES SEED (little-endian input)");
    }
    std::ifstream input(argv[1], std::ios::binary);
    std::array<std::int32_t, 2> header{};
    input.read(reinterpret_cast<char *>(header.data()), sizeof(header));
    auto [n, m] = header;
    int count = std::stoi(argv[2]);
    auto seed = static_cast<std::uint32_t>(std::stoul(argv[3]));
    if (!input || n <= 0 || m < 1 || count < 1) throw std::runtime_error("invalid graph or query count");
    std::vector<Edge> edges;
    edges.reserve(m);
    for (int i = 0; i < m; ++i) {
        std::array<std::int32_t, 2> pair{};
        input.read(reinterpret_cast<char *>(pair.data()), sizeof(pair));
        if (!input || pair[0] < 0 || pair[1] >= n || pair[0] >= pair[1]) {
            throw std::runtime_error("invalid undirected edge");
        }
        edges.push_back({pair[0], pair[1], 1});
    }
    Study study(n, edges);
    std::cout << std::fixed << std::setprecision(3)
              << "{\"vertices\":" << n << ",\"edges\":" << m
              << ",\"retained\":" << study.compression().retained_count()
              << ",\"corridors\":" << study.compression().corridor_count()
              << ",\"brute_force_queries\":" << checks << ",\"queries\":" << count
              << ",\"seed\":" << seed << ",\"trials\":3,\"landmarks\":" << landmarks
              << ",\"full_index_ms\":" << study.base_index_time()
              << ",\"corridor_index_ms\":" << study.corridor_index_time() << ",\"workloads\":[";
    benchmark(study, count, 0, seed);
    std::cout << ',';
    benchmark(study, count, std::min(32, m), seed);
    std::cout << "]}\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
