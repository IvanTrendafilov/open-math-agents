"""Exact Euler-product bound for sixty possible generators of deletion cofactors."""
from fractions import Fraction
from math import isqrt


def main():
    primes = [n for n in range(3, 284, 2)
              if all(n % d for d in range(2, isqrt(n) + 1))]
    assert len(primes) == 60 and primes[-1] == 283
    scale = 10**12
    product = scale
    total = 0
    for p in reversed(primes):
        root = isqrt(p*scale**2)
        # sqrt(p)/(sqrt(p)-1) is decreasing as a function of sqrt(p).
        den = root - scale
        product = (product*root + den - 1) // den
        total += product
    total += product
    assert total < 16650 * scale
    cutoff = 450000**2
    low = Fraction(326,100) + Fraction(262,1000) + Fraction(1,1000) - Fraction(5,6) - Fraction(15,16)
    tail = Fraction(1,cutoff) + Fraction(2*total,450000*scale) + Fraction(1,10**10)
    assert low + tail + Fraction(1,100) < Fraction(46,25)
    print(f'Euler-product coefficient <= {total}/{scale} < 16650')
    print('Reciprocal mass outside any multiplicative group of rank 60 exceeds 1/100')


if __name__ == '__main__':
    main()
