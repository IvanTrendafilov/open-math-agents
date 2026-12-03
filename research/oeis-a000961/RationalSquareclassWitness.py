"""An exact positive rational point with seven independent squareclasses."""
from fractions import Fraction as Q
from math import prod


def crt(residues, moduli):
    modulus = prod(moduli)
    return sum(a * (modulus // m) * pow(modulus // m, -1, m)
               for a, m in zip(residues, moduli)) % modulus


def valuation(x, p):
    def order(n):
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        return exponent
    assert x
    return order(abs(x.numerator)) - order(x.denominator)


primes = [p for p in (13, 17, 19, 23, 29, 31, 37, 41, 43)
          if (6**6 - 5**6) % p][:7]
moduli = [p*p for p in primes]
period = prod(moduli)
denominator = 10**6 * period + 1
xs = []
for j in range(6):
    residues = []
    for i, p in enumerate(primes):
        r = 1 + p if i == j else pow(6, -1, p*p)
        if i == 6 and j == 0:
            r += p
        residues.append(denominator*r)
    residue = crt(residues, moduli)
    target = Q(265+j, 1000)
    numerator = residue + period * round((target*denominator-residue)/period)
    xs.append(Q(numerator, denominator))
a0 = prod(1-x for x in xs)
xs.append((2-sum(xs)-a0)/(1-a0))
a = prod(1-x for x in xs)
assert sum(xs)+a == 2 and len(set(xs)) == 7
assert all(0 < x < Q(1, 3) for x in xs)
n = 1/prod(xs)
values = [n*((1-a)/x-1) for x in xs]
matrix = [[valuation(value, p) for value in values] for p in primes]
assert matrix == [[int(i == j) for j in range(7)] for i in range(7)]
print("F=2; seven distinct coordinates in (0, 1/3); witness primes:", primes)
for row in matrix:
    print(*row)
