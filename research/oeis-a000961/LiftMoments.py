"""Exact checks for the moment determinant and lifted deletion rows."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod


def order(value, prime):
    assert value > 0
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def determinant(matrix):
    rows = [row[:] for row in matrix]
    result = Q(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            result = -result
        lead = rows[i][i]
        result *= lead
        for j in range(i + 1, len(rows)):
            ratio = rows[j][i] / lead
            for k in range(i + 1, len(rows)):
                rows[j][k] -= ratio * rows[i][k]
    return result


def check(primes):
    n = prod(primes)
    a = prod(p - 1 for p in primes)
    c = 1 - Q(a, n)
    xs = [Q(1, p) for p in primes]
    nodes = [c, *xs]
    orders = {p: order(n // p - a // (p - 1), p) for p in primes}
    moments = [c**j - sum(x**j for x in xs) for j in range(2 * len(nodes) + 1)]
    assert 0 < moments[2] < 1
    if all(t >= 1 for t in orders.values()):
        assert moments[2].denominator == prod(p for p, t in orders.items() if t == 1)
    for m in range(1, len(nodes) + 1):
        det = determinant([[moments[i+j+2] for j in range(m)] for i in range(m)])
        assert (-1)**(m-1) * det > 0
        expansion = Q(0)
        for indices in combinations(range(len(nodes)), m):
            term = prod((1 if i == 0 else -1) * nodes[i]**2 for i in indices)
            term *= prod((nodes[i]-nodes[j])**2 for i, j in combinations(indices, 2))
            expansion += term
        assert det == expansion
        bound = prod(p**(max(0, 2*m-t) + max(0, 2*m-2-t)) for p, t in orders.items())
        assert bound % det.denominator == 0
        for p, t in orders.items():
            if t >= 1:
                assert order(moments[2].denominator, p) == int(t == 1)
    return orders


if __name__ == "__main__":
    small = (3, 5, 7, 11, 13, 17)
    cases = [s for k in range(2, 6) for s in combinations(small, k)]
    for s in cases:
        check(s)
    for depth, q in enumerate((1319, 929869, 4016869), start=2):
        assert all(q % d for d in range(2, isqrt(q) + 1))
        orders = check((5, 7, q))
        assert orders[5] >= depth and orders[7] >= depth and orders[q] == 0
        print(f"(5, 7, {q}) has deletion orders {tuple(orders.values())}")
    print(f"Checked {len(cases) + 3} prime sets with exact fractions.")
