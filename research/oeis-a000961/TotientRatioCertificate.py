"""Directed rational bounds on N/phi(N) for the quotients K=2 and K=3."""
from fractions import Fraction as F
from math import isqrt


def log_bounds(x, terms=320):
    """Use log x = 2 atanh((x-1)/(x+1)); here x>=1."""
    y = (x-1)/(x+1)
    assert 0 <= y < 1
    total = sum(2*y**(2*i+1)/(2*i+1) for i in range(terms))
    tail = 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return total, total+tail


def correction(p, terms=18):
    low = sum(F(1,j*p**j) for j in range(2,terms+1))
    return low, low+F(1,(terms+1)*(p-1)*p**terms)


def main():
    cutoff = 10000
    scale = 10**12
    primes = [p for p in range(3,cutoff+1,2)
              if all(p % q for q in range(2,isqrt(p)+1))]
    upper = {}
    for p in primes:
        _, hi = correction(p)
        upper[p] = F(-(-hi.numerator*scale//hi.denominator),scale)
    tail = F(1,2*cutoff)
    no3 = max(sum(upper[p] for p in primes if p>=7),
              sum(upper[p] for p in primes if p>=5 and p%5!=1)) + tail
    three_only = sum(upper[p] for p in primes if p==3 or (p>=11 and p%3==2))+tail
    both = sum(upper[p] for p in primes if p==3 or (p>=5 and p%3==2 and p%5!=1))+tail
    lo3 = correction(3)[0]
    lo5 = correction(5)[0]
    cases = [(2, F(0), no3, F(630,100), F(666,100)),
             (3, F(0), no3, F(1905,100), F(1999,100)),
             (3, lo3, three_only, F(2056,100), F(2079,100)),
             (3, lo3+lo5, both, F(2106,100), F(2120,100))]
    for x in (F(32), F(53001,1000)):
        assert log_bounds(x)[1] + 1/x < 4
    for K, low, high, left, right in cases:
        assert log_bounds(left)[1] + 1/left < K+low
        assert K+high < log_bounds(right)[0] + 1/right
        print(K, left, '< N/phi(N) <',right)


if __name__ == '__main__':
    main()
