"""Certify omitted reciprocal mass among primes from 5 through one million.

Every edge p--q has p | q-1. A support coprime to its totient misses at
least one endpoint. The sum of incident weights fits each vertex's 1/p.
"""
from array import array
from math import isqrt

LIMIT = 1_000_000
SCALE = 2**40


def main():
    least = array('I', range(LIMIT + 1))
    prime = bytearray(b'\x01') * (LIMIT + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(LIMIT) + 1):
        if least[p] == p:
            for n in range(p * p, LIMIT + 1, p):
                if least[n] == n:
                    least[n] = p
        if prime[p]:
            prime[p*p::p] = bytes((LIMIT - p*p)//p + 1)

    capacity = array('Q', [0]) * (LIMIT + 1)
    used = array('Q', [0]) * (LIMIT + 1)
    for p in range(5, LIMIT + 1):
        if prime[p]:
            capacity[p] = SCALE // p
    weight = 0
    for q in range(LIMIT - 1, 4, -2):
        if not capacity[q]:
            continue
        n = q - 1
        factors = []
        while n > 1:
            p = least[n]
            assert prime[p] and n % p == 0
            while n % p == 0:
                n //= p
            if p >= 5:
                factors.append(p)
        for p in sorted(factors, key=lambda p: (-capacity[p], p)):
            amount = min(capacity[p], capacity[q])
            assert p < q and (q - 1) % p == 0 and prime[p] and prime[q]
            capacity[p] -= amount
            capacity[q] -= amount
            used[p] += amount
            used[q] += amount
            weight += amount
    assert sum(used) == 2 * weight
    assert all(used[p] * p <= SCALE for p in range(5, LIMIT + 1))
    assert weight == 1030806183629 and 100 * weight > 93 * SCALE
    print(f'Certified omitted reciprocal mass >= {weight}/{SCALE} > 93/100')


if __name__ == '__main__':
    main()
