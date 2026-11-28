#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <queue>
#include <string>
#include <string_view>
#include <vector>

namespace {
struct Node {
    Node() { next.fill(-1); }
    std::array<int, 256> next;
    std::uint64_t output = 0;
};

class Matcher {
  public:
    Matcher(const char *packed, const std::size_t *offsets, std::size_t size) {
        std::vector<Node> nodes(1);
        for (std::size_t i = 0; i < size; ++i) {
            patterns.emplace_back(packed + offsets[i], offsets[i + 1] - offsets[i]);
            int state = 0;
            for (unsigned char byte : patterns.back()) {
                if (!classes[byte]) classes[byte] = alphabet++;
                if (nodes[state].next[byte] < 0) {
                    nodes[state].next[byte] = static_cast<int>(nodes.size());
                    nodes.emplace_back();
                }
                state = nodes[state].next[byte];
            }
            nodes[state].output |= std::uint64_t{1} << i;
        }

        std::queue<int> queue;
        std::vector<int> failure(nodes.size());
        for (int byte = 0; byte < 256; ++byte) {
            auto &next = nodes[0].next[byte];
            if (next < 0) next = 0;
            else queue.push(next);
        }
        while (!queue.empty()) {
            int state = queue.front();
            queue.pop();
            for (int byte = 0; byte < 256; ++byte) {
                auto &next = nodes[state].next[byte];
                int fallback = nodes[failure[state]].next[byte];
                if (next < 0) {
                    next = fallback;
                } else {
                    failure[next] = fallback;
                    nodes[next].output |= nodes[fallback].output;
                    queue.push(next);
                }
            }
        }

        transitions.resize(nodes.size() * alphabet);
        outputs.resize(nodes.size());
        for (std::size_t state = 0; state < nodes.size(); ++state) {
            for (std::size_t byte = 0; byte < 256; ++byte) {
                transitions[state * alphabet + classes[byte]] = nodes[state].next[byte];
            }
            outputs[state] = nodes[state].output;
        }
    }

    void scan(const char *bytes, std::size_t size, std::int64_t *counts, int sign) const {
        std::size_t state = 0;
        for (std::size_t i = 0; i < size; ++i) {
            state = transitions[state * alphabet + classes[static_cast<unsigned char>(bytes[i])]];
            std::uint64_t matches = outputs[state];
            while (matches) {
                counts[std::countr_zero(matches)] += sign;
                matches &= matches - 1;
            }
        }
    }

    void find_each(std::string_view bytes, std::int64_t *counts) const {
        for (std::size_t i = 0; i < patterns.size(); ++i) {
            std::size_t start = 0;
            while ((start = bytes.find(patterns[i], start)) != std::string_view::npos) {
                ++counts[i];
                ++start;
            }
        }
    }

  private:
    std::array<std::size_t, 256> classes{};
    std::size_t alphabet = 1;
    std::vector<std::string> patterns;
    std::vector<std::uint32_t> transitions;
    std::vector<std::uint64_t> outputs;
};
}  // namespace

extern "C" Matcher *literal_create(const char *packed, const std::size_t *offsets,
                                   std::size_t count) {
    try {
        return new Matcher(packed, offsets, count);
    } catch (...) {
        return nullptr;
    }
}

extern "C" void literal_delete(Matcher *matcher) { delete matcher; }

extern "C" void literal_full(const Matcher *matcher, const char *text, std::size_t size,
                             std::int64_t *counts) {
    matcher->scan(text, size, counts, 1);
}

extern "C" void literal_find_each(const Matcher *matcher, const char *text, std::size_t size,
                                  std::int64_t *counts) {
    matcher->find_each(std::string_view(text, size), counts);
}

extern "C" void literal_delta(const Matcher *matcher, const char *before, const char *after,
                              const std::size_t *windows, std::size_t size, std::int64_t *counts) {
    for (std::size_t i = 0; i < size; ++i) {
        const std::size_t *w = windows + 4 * i;
        matcher->scan(before + w[0], w[1] - w[0], counts, -1);
        matcher->scan(after + w[2], w[3] - w[2], counts, 1);
    }
}

extern "C" void literal_line_offsets(const char *text, std::size_t size, std::size_t *offsets) {
    const char *cursor = text, *end = text + size;
    *offsets++ = 0;
    while (cursor < end) {
        const auto *newline = static_cast<const char *>(std::memchr(cursor, '\n', end - cursor));
        if (!newline) {
            *offsets = size;
            break;
        }
        cursor = newline + 1;
        *offsets++ = static_cast<std::size_t>(cursor - text);
    }
}
