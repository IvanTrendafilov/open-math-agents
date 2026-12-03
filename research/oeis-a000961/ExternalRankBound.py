"""Combine the exact mask charges, Euler products and smooth-number tails."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod
import sys


def primes(limit):
    return [p for p in range(2,limit+1)
            if all(p % q for q in range(2,isqrt(p)+1))]


def reciprocal_integral(bases, cutoff):
    """Integral of Psi(t/2)/t^2 above the cutoff, counting exponent vectors."""
    @lru_cache(maxsize=None)
    def visit(i, d):
        if i == len(bases):
            return F(1,max(cutoff,2*d))
        if 2*d > cutoff:
            return F(1,2*d)*prod(F(p,p-1) for p in bases[i:])
        base = bases[i]
        total = F()
        while 2*d <= cutoff:
            total += visit(i+1,d)
            d *= base
        return total+visit(i,d)
    return visit(0,1)


@lru_cache(maxsize=None)
def tail(bases, cutoff):
    return (F(1,cutoff) + reciprocal_integral(bases, cutoff)
            + sum(reciprocal_integral(bases[i:],cutoff) for i in range(len(bases))))


def main():
    cutoff = 521
    named = [5,7,11,13,17,19,23,29]
    available = primes(150)[1:]
    large_cutoff = 1000
    euler = F(2,3)*prod(1+F(p,(p-1)*(p*p-1)) for p in primes(large_cutoff) if p>2)
    # Above B, the sum of the Euler-factor increments is at most (B+1)/B^2.
    euler /= 1-F(large_cutoff+1,large_cutoff**2)
    assert euler < F(883,1000)
    slope = F(22,3)
    t0 = F(84,5)
    first = slope*(1/t0+F(2,3)/t0**3)
    second = F(883,1000)*(7*F(16,19)+F(17,2)*F(3,19))/(2*slope)
    rank = 6
    caps = {}
    for line in sys.stdin:
        mask, exceptions, numerator = map(int,line.split())
        assert (mask,exceptions) not in caps
        caps[mask,exceptions] = F(numerator,2**48)
    maxima = {}
    for odd_k in (False, True):
        for mask in range(1<<len(named)):
            present = [p for i,p in enumerate(named) if mask & (1<<i)]
            normal = all((p-1)%q for p in present for q in present)
            pred = {p:{l for l in available if (p-1)%l==0} for p in present}
            forced = sum(not any(all(l not in pred[q] for q in present if q!=p)
                                 for l in pred[p]) for p in present)
            eligible = [l for l in available if (odd_k or l!=3)
                        and all(p%l and (p-1)%l for p in present)]
            assert len(eligible) >= rank
            restriction = prod(1+F(p,(p-1)*(p*p-1)) for p in present)
            large = first + second/restriction
            for high in range(rank+1):
                bases = tuple(eligible[:rank-high] + [cutoff+1]*high)
                if not normal:
                    assert (mask,high+2) not in caps
                    continue
                for smooth in range(3):
                    exceptions = high+smooth
                    if exceptions < forced:
                        assert (mask,exceptions) not in caps
                        continue
                    # Exactly this many pure rows through the cutoff were
                    # already counted in the mask calculation.
                    cap = caps[mask,exceptions]
                    upper = cap+large+tail(bases,cutoff)-F(exceptions,cutoff)+F(1,10**10)
                    if odd_k not in maxima or upper > maxima[odd_k][0]:
                        maxima[odd_k] = (upper,mask,high,smooth)
    for odd_k, minimum in [(False,F(46,25)),(True,F(7,3))]:
        upper,mask,high,smooth = maxima[odd_k]
        margin = minimum-upper
        assert margin > F(1,100)
        print('odd k' if odd_k else 'even k', 'maximizing mask',mask,
              'large and smooth rows',high,smooth,
              'certified lower bound on omitted mass',int(100000*margin),'/ 100000')


if __name__ == '__main__':
    main()
