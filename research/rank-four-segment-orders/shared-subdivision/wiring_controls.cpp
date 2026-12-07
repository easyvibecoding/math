#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>

class CrossingSearch {
    static constexpr int capacity = 8;
    const int size;
    std::array<std::array<int, capacity>, capacity> group;
    std::array<std::array<int, 2>, capacity> block_size{};
    std::array<int, capacity> initial{}, order{}, rank{}, count{}, first{};
    std::unordered_set<std::uint64_t> rejected_or_explored;
    std::uint64_t states = 0;

    bool allows(int a, int b) const {
        if (group[a][b] == -1 || count[a] == 0) {
            return true;
        }
        return (group[a][b] == first[a]) == (count[a] < block_size[a][first[a]]);
    }

    bool visit(int remaining, std::uint64_t key) {
        if (remaining == 0) {
            return true;
        }
        // With fixed initial order, the current permutation determines the
        // crossed pairs. In a valid prefix this also determines each first block.
        if (!rejected_or_explored.insert(key).second) {
            return false;
        }
        ++states;
        for (int i = 0; i + 1 < size; ++i) {
            int a = order[i];
            int b = order[i + 1];
            if (rank[a] > rank[b] || !allows(a, b) || !allows(b, a)) {
                continue;
            }
            bool marked = group[a][b] != -1;
            if (marked) {
                if (count[a]++ == 0) first[a] = group[a][b];
                if (count[b]++ == 0) first[b] = group[b][a];
            }
            std::swap(order[i], order[i + 1]);
            auto diff = static_cast<std::uint64_t>(a ^ b);
            if (visit(remaining - 1, key ^ (diff << (4 * i)) ^ (diff << (4 * (i + 1))))) {
                return true;
            }
            std::swap(order[i], order[i + 1]);
            if (marked) {
                --count[a];
                --count[b];
            }
        }
        return false;
    }

public:
    explicit CrossingSearch(int n) : size(n) {
        for (auto& row : group) row.fill(-1);
        std::iota(initial.begin(), initial.end(), 0);
    }

    void mark(int a, int b, int a_group, int b_group) {
        group[a][b] = a_group;
        group[b][a] = b_group;
        ++block_size[a][a_group];
        ++block_size[b][b_group];
    }

    bool run() {
        do {
            order = initial;
            count.fill(0);
            rejected_or_explored.clear();
            std::uint64_t key = 0;
            for (int i = 0; i < size; ++i) {
                rank[initial[i]] = i;
                key |= static_cast<std::uint64_t>(initial[i]) << (4 * i);
            }
            if (visit(size * (size - 1) / 2, key)) {
                return true;
            }
        } while (std::next_permutation(initial.begin(), initial.begin() + size));
        return false;
    }

    std::uint64_t explored() const { return states; }
};

bool check(int n, int blue_step, int second_cut, bool expected) {
    CrossingSearch search(n + 1);
    for (int i = 0; i < n; ++i) {
        search.mark(i, (i + blue_step) % n, 1, 1);
        if (i != 0 && i != second_cut) {
            search.mark(i, (i + 1) % n, 0, 0);
        }
    }
    search.mark(n, 0, 0, 0);
    search.mark(n, 1, 0, 0);
    search.mark(n, second_cut, 1, 0);
    search.mark(n, second_cut + 1, 1, 0);
    bool realizable_order = search.run();
    std::cout << n << ' ' << blue_step << ' ' << second_cut
              << " allowable=" << realizable_order << " states=" << search.explored() << '\n';
    return realizable_order == expected;
}

bool check_even_rewired() {
    constexpr int n = 6;
    CrossingSearch search(n + 1);
    for (int i = 0; i < n; ++i) {
        search.mark(i, (i + 1) % n, 1, 1);
        if (i != n - 1 && i != 0) {
            search.mark(i, (i + 2) % n, 0, 0);
        }
    }
    search.mark(n, 0, 0, 0);
    search.mark(n, 1, 0, 0);
    search.mark(n, n - 1, 1, 0);
    search.mark(n, 2, 1, 0);
    bool realizable_order = search.run();
    std::cout << "6 rewired allowable=" << realizable_order << " states=" << search.explored() << '\n';
    return !realizable_order;
}

bool check_open_blue() {
    CrossingSearch search(5);
    search.mark(0, 1, 0, 0);
    search.mark(2, 3, 0, 0);
    search.mark(0, 2, 1, 1);
    search.mark(2, 1, 1, 1);
    search.mark(1, 3, 1, 1);
    search.mark(4, 1, 0, 0);
    search.mark(4, 2, 0, 0);
    search.mark(4, 0, 1, 0);
    search.mark(4, 3, 1, 0);
    bool realizable_order = search.run();
    std::cout << "4 open blue allowable=" << realizable_order << " states=" << search.explored() << '\n';
    return !realizable_order;
}

int main() {
    bool five = check(5, 2, 2, false);
    // Renumber the seven supports in far-cycle order so the removed edges
    // have step one. Blue step four corresponds to the original near cycle.
    bool eight = check(7, 4, 3, false);
    bool positive = check(7, 2, 3, true);
    bool even_rewired = check_even_rewired();
    bool open_blue = check_open_blue();
    return five && eight && positive && even_rewired && open_blue ? 0 : 1;
}
