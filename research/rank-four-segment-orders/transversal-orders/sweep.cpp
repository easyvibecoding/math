#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>

namespace {
constexpr int support_count = 6;
constexpr int crossing_count = support_count * (support_count - 1) / 2;
constexpr char labels[] = "ABCDXY";
using Row = std::array<int, support_count>;

// A negative entry means an unmarked intersection. The zeroes on X and Y
// record marks only; their block choices are read from a completed order.
constexpr std::array<Row, support_count> block = {{
    {{-1, 0, 1, 0, 1, -1}},
    {{0, -1, 0, 1, -1, 1}},
    {{0, 0, -1, -1, 1, 1}},
    {{0, 0, -1, -1, 1, 1}},
    {{0, -1, 0, 0, -1, 0}},
    {{-1, 0, 0, 0, 0, -1}},
}};

class Sweep {
    Row initial_rank{}, order{}, count{};
    std::array<Row, support_count> contacts{};
    std::set<std::string> profiles;
    std::uint64_t prefixes = 0, completed = 0;

    bool can_cross(int support, int neighbor) const {
        if (support >= 4 || count[support] == 0 || block[support][neighbor] < 0) {
            return true;
        }
        int first = contacts[support][0];
        bool in_first_block = block[support][neighbor] == block[support][first];
        return in_first_block == (count[support] < 2);
    }

    void record() {
        ++completed;
        std::string profile;
        for (int support = 4; support < support_count; ++support) {
            int other = support == 4 ? 5 : 4;
            auto row = contacts[support];
            auto end = row.begin() + count[support];
            auto shared = std::find(row.begin(), end, other);
            profile += labels[row[(shared - row.begin()) ^ 1]];
            (void)std::remove(row.begin(), end, other);
            profile += labels[row[1]];
        }
        profiles.insert(profile);
    }

    void visit(int crossed) {
        ++prefixes;
        if (crossed == crossing_count) {
            record();
            return;
        }
        for (int i = 0; i + 1 < support_count; ++i) {
            int a = order[i], b = order[i + 1];
            if (initial_rank[a] > initial_rank[b] || !can_cross(a, b) || !can_cross(b, a)) {
                continue;
            }
            bool marked = block[a][b] >= 0;
            if (marked) {
                contacts[a][count[a]++] = b;
                contacts[b][count[b]++] = a;
            }
            std::swap(order[i], order[i + 1]);
            visit(crossed + 1);
            std::swap(order[i], order[i + 1]);
            if (marked) {
                --count[a];
                --count[b];
            }
        }
    }

public:
    void run() {
        Row start;
        std::iota(start.begin(), start.end(), 0);
        do {
            order = start;
            for (int i = 0; i < support_count; ++i) {
                initial_rank[start[i]] = i;
            }
            visit(0);
        } while (std::next_permutation(start.begin(), start.end()));
        for (const auto& profile : profiles) {
            std::cout << profile << '\n';
        }
        std::cout << profiles.size() << ' ' << prefixes << ' ' << completed << '\n';
    }
};
} // namespace

int main() {
    Sweep().run();
}
