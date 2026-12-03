#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <vector>

// The reciprocal weights use units of 2^-44. The final bounds use millionths.
using Weight = std::uint64_t;
constexpr Weight scale = Weight{1} << 44;
constexpr int limit = 30000000;

Weight ceiling(Weight a, Weight b) { return a / b + (a % b != 0); }

int main() {
    std::vector<int> least(limit + 1), primes;
    for (int n = 2; n <= limit; ++n) {
        if (least[n] == 0) {
            least[n] = n;
            primes.push_back(n);
        }
        for (int p : primes) {
            if (p > least[n] || p > limit / n) break;
            least[p * n] = p;
        }
    }

    Weight reciprocal = 0, log_majorant = 0;
    for (int p : primes) {
        if (p > 1000000) break;
        if (p % 3 != 1) continue;
        int bits = 0;
        for (int n = p; n; n /= 2) ++bits;
        reciprocal += scale / p;
        log_majorant += bits * ceiling(scale, p);
    }
    if (1000 * reciprocal <= 955 * scale || 7 * log_majorant >= 61 * scale) return 1;

    const std::array<int, 3> seeds = {5, 11, 17};
    const std::array<int, 6> smallest = {7, 13, 19, 31, 37, 43};
    std::vector<int> group(limit / 2 + 1);
    std::vector<Weight> capacity(limit / 2 + 1);
    Weight worst = 0;
    for (int mask = 0; mask < 8; ++mask) {
        if ((mask & 3) == 3) continue;  // 5 divides 11-1.
        std::fill(capacity.begin(), capacity.end(), 0);
        std::vector<Weight> bins(limit / 2 + 1);
        for (int p : primes) {
            if (p < 5 || p % 3 != 2) continue;
            bool allowed = true;
            for (int i = 0; i < 3; ++i) {
                if (mask & (1 << i)) allowed &= (p - 1) % seeds[i] != 0;
                else allowed &= p != seeds[i];
            }
            if (!allowed) continue;
            int bin = 0;
            for (int n = p - 1; n > 1; n /= least[n]) {
                if (least[n] % 3 == 1) { bin = least[n]; break; }
            }
            group[p / 2] = bin;
            capacity[p / 2] = ceiling(scale, p);
            bins[bin] += capacity[p / 2];
        }

        // Every edge joins incompatible primes. Charge the corresponding bin once.
        for (auto it = primes.rbegin(); it != primes.rend(); ++it) {
            const int p = *it;
            if (p < 5 || capacity[p / 2] == 0) continue;
            int n = p - 1;
            while (n > 1 && capacity[p / 2] > 0) {
                const int q = least[n];
                if (q >= 5 && group[q / 2] == group[p / 2]) {
                    Weight charge = std::min(capacity[p / 2], capacity[q / 2]);
                    capacity[p / 2] -= charge;
                    capacity[q / 2] -= charge;
                    bins[group[p / 2]] -= charge;
                }
                do { n /= q; } while (n % q == 0);
            }
        }

        Weight small_mass = bins[0];
        bins[0] = 0;
        std::partial_sort(bins.begin(), bins.begin() + 6, bins.end(), std::greater<Weight>());
        const int seed = mask & 1 ? 5 : mask & 2 ? 11 : mask & 4 ? 17 : 0;
        const Weight classes = seed ? seed - 2 : 1;
        const Weight phi = seed ? 2 * (seed - 1) : 2;
        const Weight integral = seed == 5 ? 1392 : seed == 11 ? 1399 : seed == 17 ? 1403 : 1380;
        const Weight medium = ceiling(2008000 * classes, phi) + 1610 * classes;
        Weight numerator = 1, denominator = 1;
        for (int j = 0; j <= 6; ++j) {
            // small_mass * 10^6 fits in two words.
            Weight low = static_cast<Weight>((static_cast<__uint128_t>(small_mass) * 1000000 + scale - 1) / scale);
            Weight tail = ceiling(1000 * integral * classes * numerator, phi * denominator) + 1000;
            Weight deleted = ceiling(1000000 * (6 - j), 29);
            Weight bound = low + medium + tail + deleted;
            worst = std::max(worst, bound);
            if (j == 6) break;
            small_mass += bins[j];
            numerator *= smallest[j];
            denominator *= smallest[j] - 1;
        }
    }
    std::printf("Maximum upper bound including deleted rows: %llu / 1000000\n",
                static_cast<unsigned long long>(worst));
    return worst < 2596000 ? 0 : 1;
}
