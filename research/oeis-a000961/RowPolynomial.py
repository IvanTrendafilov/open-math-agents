"""Exact fixed-K reduction and an all-but-one local example, using SymPy."""
from fractions import Fraction
from math import prod
from sympy import Poly, QQ, isprime, symbols


def reduce_on_fiber(expression, variables, target):
    """Return remainder, multiplier, and an obstructing variable (None for a constant)."""
    polynomial = Poly(expression, *variables, domain=QQ)
    equation = Poly(sum(variables) + prod(1 - x for x in variables) - target,
                    *variables, domain=QQ)
    multiplier = Poly(0, *variables, domain=QQ)
    while True:
        index = next((i for i, x in enumerate(variables) if polynomial.degree(x) > 0), None)
        if index is None:
            return polynomial, multiplier, None
        x = variables[index]
        others = variables[:index] + variables[index + 1:]
        degree = polynomial.degree(x)
        leading = Poly(polynomial.as_expr().coeff(x, degree), *others, domain=QQ)
        row = Poly(1 - prod(1 - y for y in others), *others, domain=QQ)
        quotient, remainder = leading.div(row)
        if not remainder.is_zero:
            return polynomial, multiplier, x
        term = Poly(x ** (degree - 1) * quotient.as_expr(), *variables, domain=QQ)
        polynomial -= term * equation
        multiplier += term


def finite_example():
    core = (11, 13)
    n = prod(core)
    a = prod(p - 1 for p in core)
    b = a + sum(n // p for p in core)
    gap = 2 * n - b
    c = n - a
    modulus = n**4
    q = c * pow(gap, -1, modulus) % modulus
    while q <= c or not isprime(q):
        q += modulus
    assert q < 2**64 and (q * gap - c) % modulus == 0
    values = tuple(Fraction(1, p) for p in (*core, q))
    f = sum(values) + prod(1 - x for x in values)
    moment = (sum(values) - 1)**2 - sum(x*x for x in values)
    assert (f - 2).numerator % (n**3) == 0
    assert f.denominator == q
    assert moment.denominator % 11 == 0
    print("Core primes", core, "final prime", q)
    print("F - 2 =", f - 2, "second moment =", moment)


if __name__ == "__main__":
    xs = symbols("x0:4")
    f = sum(xs) + prod(1 - x for x in xs)
    for candidate in [7 + (f - 2) * (xs[0]**3 + xs[1]*xs[3]),
                      (sum(xs) - 1)**2 - sum(x*x for x in xs)]:
        rem, mul, obstruction = reduce_on_fiber(candidate, xs, 2)
        assert Poly(candidate, *xs, domain=QQ) == rem + mul * Poly(f - 2, *xs, domain=QQ)
        if obstruction is None:
            assert rem.as_expr() == 7
        else:
            assert obstruction == xs[0]
    finite_example()
