// Finite contribution in the shifted-prime matching bound for OEIS A000961.
// Compile with c++ -O3 -std=c++17 ShiftedMatchingCertificate.cpp -o check.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int cutoff = 30000000;
constexpr int predecessorLimit = 20000000;
constexpr std::int64_t scale = std::int64_t{1} << 48;
constexpr std::array<int, 4> small{5, 7, 11, 13};

std::int64_t weight(int p) {
    return (scale + p - 1) / p;
}

bool eligible(int p, int mask) {
    if (p < 5) return false;
    for (unsigned i = 0; i < small.size(); ++i) {
        if ((mask >> i) & 1) {
            if ((p - 1) % small[i] == 0) return false;
        } else if (p == small[i]) {
            return false;
        }
    }
    return true;
}
}

int main() {
    std::vector<int> least(cutoff + 1), primes;
    for (int n = 2; n <= cutoff; ++n) {
        if (!least[n]) {
            least[n] = n;
            primes.push_back(n);
        }
        for (int p : primes) {
            if (p > least[n] || p > cutoff / n) break;
            least[n * p] = p;
        }
    }

    // Independent primality table for checking each progression directly.
    std::vector<bool> prime(cutoff + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p <= cutoff / p; ++p) {
        if (prime[p]) {
            for (int n = p * p; n <= cutoff; n += p) prime[n] = false;
        }
    }

    std::int64_t maximum = 0;
    for (int mask = 0; mask < 16; ++mask) {
        bool possible = true;
        for (unsigned i = 0; i < small.size(); ++i) {
            if (((mask >> i) & 1) && !eligible(small[i], mask)) possible = false;
        }
        if (!possible) continue;
        std::vector<int> first(predecessorLimit + 1, cutoff);
        for (int p : primes) {
            if (!eligible(p, mask)) continue;
            for (int n = p - 1; n > 1;) {
                int ell = least[n];
                if (ell <= predecessorLimit && first[ell] == cutoff) first[ell] = p;
                do { n /= ell; } while (n % ell == 0);
            }
        }
        std::int64_t total = 0;
        for (int ell = 2; ell <= predecessorLimit; ++ell) {
            if (!prime[ell]) continue;
            int expected = cutoff;
            for (int p = ell + 1; p <= cutoff; p += ell) {
                if (prime[p] && eligible(p, mask)) {
                    expected = p;
                    break;
                }
            }
            if (expected != first[ell]) return 1;
            total += weight(expected);
        }
        std::cout << mask << ' ' << total << '\n';
        if (total > maximum) maximum = total;
    }
    std::cout << "maximum " << maximum << " / " << scale << '\n';
    return 100 * maximum < 77 * scale ? 0 : 1;
}
