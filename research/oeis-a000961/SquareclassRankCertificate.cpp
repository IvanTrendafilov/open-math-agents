#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Weight = std::int64_t;
constexpr int limit = 1000000;
constexpr int rank_bound = 52;
constexpr Weight scale = Weight{1} << 40;

Weight ceiling(Weight a, Weight b) { return (a + b - 1) / b; }

int main() {
    std::vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p * p <= limit; ++p) {
        if (prime[p])
            for (int q = p * p; q <= limit; q += p) prime[q] = false;
    }
    const std::vector<int> small = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43};
    std::vector<int> one, three;
    for (int p = 5; p <= limit; ++p) {
        if (prime[p]) (p % 4 == 1 ? one : three).push_back(p);
    }
    std::vector<std::pair<int,int>> conflicts;
    for (int p : one) {
        for (int q = 1 + 4 * p; q <= limit; q += 4 * p)
            if (prime[q]) conflicts.emplace_back(p, q);
    }

    Weight maximum = 0;
    int worst_mask = 0;
    const int count = static_cast<int>(small.size());
    for (int mask = 0; mask < (1 << count); ++mask) {
        std::vector<int> present;
        bool consistent = true;
        for (int i = 0; i < count; ++i) {
            if (!(mask & (1 << i))) continue;
            for (int p : present)
                if ((small[i] - 1) % p == 0) consistent = false;
            present.push_back(small[i]);
        }
        if (!consistent) continue;
        auto eligible = [&](int p) {
            for (int i = 0; i < count; ++i)
                if (p == small[i] && !(mask & (1 << i))) return false;
            for (int q : present)
                if ((p - 1) % q == 0) return false;
            return true;
        };

        std::vector<Weight> capacity(limit + 1);
        Weight bound = 0;
        for (int p : one) {
            if (eligible(p)) {
                capacity[p] = ceiling(scale, p);
                bound += capacity[p];
            }
        }
        for (auto [p, q] : conflicts) {
            Weight weight = std::min(capacity[p], capacity[q]);
            capacity[p] -= weight;
            capacity[q] -= weight;
            bound -= weight;
        }
        int used = 0;
        for (int p : three) {
            if (eligible(p)) {
                bound += ceiling(scale, p);
                if (++used == 2 * rank_bound + 3) break;
            }
        }
        assert(used == 2 * rank_bound + 3);

        Weight middle = ceiling(187 * scale, 200) + ceiling(21 * scale, 10000);
        for (int r : present) {
            if (r > 23) continue;
            Weight estimate = ceiling(187 * (r-2) * scale, 200 * (r-1))
                            + ceiling(21 * (r-2) * scale, 10000);
            middle = std::min(middle, estimate);
        }
        bound += middle + ceiling(19 * scale, 1000);
        if (bound > maximum) {
            maximum = bound;
            worst_mask = mask;
        }
    }
    std::cout << "Maximum upper bound " << maximum << "/" << scale
              << ", mask " << worst_mask << '\n';
    assert(100 * maximum < 183 * scale);
}
