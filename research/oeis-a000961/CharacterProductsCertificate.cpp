#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Weight = std::int64_t;
constexpr int limit = 1000000;
constexpr int subgroup_rank = 4096;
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
    std::vector<int> candidates;
    for (int p = 5; p <= limit; ++p) {
        if (prime[p]) candidates.push_back(p);
    }
    std::vector<std::pair<int,int>> conflicts;
    for (int p : candidates) {
        for (int q = 1 + 2 * p; q <= limit; q += 2 * p)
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
        for (int p : candidates) {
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
        // Partial summation over (10^6, 2^54] costs at most 0.0021 per class.
        // Each prefix of the known primes gives a Bonferroni upper bound.
        Weight density = scale;
        int terms = 1;
        Weight middle = density + ceiling(21 * scale, 10000);
        for (int i = 0; i < static_cast<int>(present.size()); ++i) {
            const int r = present[i];
            density -= scale / (r - 1);
            ++terms;
            for (int j = 0; j < i; ++j) {
                density += ceiling(scale, (r - 1) * (present[j] - 1));
                ++terms;
            }
            middle = std::min(middle, density + ceiling(21 * terms * scale, 10000));
        }
        // h=4096 and s=1024 give n(X) <= 4s^2+4100 X^(2/3).
        static_assert(subgroup_rank == 4096);
        bound += middle + ceiling(47 * scale, 1000);
        if (bound > maximum) {
            maximum = bound;
            worst_mask = mask;
        }
    }
    std::cout << "Maximum upper bound " << maximum << "/" << scale
              << ", mask " << worst_mask << '\n';
    assert(100 * maximum < 183 * scale);
}
