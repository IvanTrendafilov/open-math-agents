// Upper bound for the small assigned primes in DeletionCofactors.txt.
// Compile with c++ -O3 -std=c++17 PrivatePredecessorCertificate.cpp -o check.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int bound = 29;
constexpr int assignmentLimit = 20000000;
constexpr int searchLimit = 30000000;
constexpr std::int64_t scale = std::int64_t{1} << 48;
constexpr std::array<int, 8> small{5, 7, 11, 13, 17, 19, 23, 29};

std::int64_t weight(int p) { return (scale + p - 1) / p; }
}

int main() {
    std::vector<bool> prime(searchLimit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p <= searchLimit / p; ++p) {
        if (prime[p]) {
            for (int n = p*p; n <= searchLimit; n += p) prime[n] = false;
        }
    }
    std::vector<int> possibleAssignments;
    for (int p = 3; p <= assignmentLimit; p += 2) {
        if (prime[p]) possibleAssignments.push_back(p);
    }
    std::int64_t maximum = 0;
    int maximizingMask = -1;
    for (unsigned mask = 0; mask < (1u << small.size()); ++mask) {
        std::vector<int> present;
        for (unsigned i = 0; i < small.size(); ++i) {
            if ((mask >> i) & 1u) present.push_back(small[i]);
        }
        bool normal = true;
        std::array<int, bound+1> occurrence{};
        for (int p : present) {
            for (int q : present) if ((p-1) % q == 0) normal = false;
            for (int ell = 3; ell < p; ell += 2) {
                if (prime[ell] && (p-1) % ell == 0) ++occurrence[ell];
            }
        }
        if (!normal) continue;
        int forcedExceptions = 0;
        for (int p : present) {
            bool hasPrivateCandidate = false;
            for (int ell = 3; ell < p; ell += 2) {
                if (occurrence[ell] == 1 && (p-1) % ell == 0) hasPrivateCandidate = true;
            }
            if (!hasPrivateCandidate) ++forcedExceptions;
        }
        if (forcedExceptions > 2) continue;
        std::vector<bool> eligible = prime;
        std::int64_t total = 0;
        for (int p : present) {
            total += weight(p);
            for (int n = p+1; n <= searchLimit; n += p) eligible[n] = false;
        }
        int remaining = 2 - forcedExceptions;
        for (int n = bound+1; remaining; ++n) {
            if (n > searchLimit) return 1;
            if (eligible[n]) {
                total += weight(n);
                --remaining;
            }
        }
        for (int ell : possibleAssignments) {
            if (ell <= bound && occurrence[ell]) continue;
            // First value congruent to 1 modulo ell which is strictly above bound.
            int n = 1 + ((bound + ell - 1) / ell) * ell;
            while (n <= searchLimit && !eligible[n]) n += ell;
            total += weight(std::min(n, searchLimit));
        }
        if (total > maximum) {
            maximum = total;
            maximizingMask = static_cast<int>(mask);
        }
    }
    std::cout << "mask " << maximizingMask << ", upper bound " << maximum << '/' << scale << '\n';
    return maximizingMask == 83 && maximum == 224449803580983LL && 5*maximum < 4*scale ? 0 : 1;
}
