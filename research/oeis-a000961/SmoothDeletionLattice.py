"""Rule out a short relation among signed odd primes modulo a power of two."""
from argparse import ArgumentParser
from math import isqrt
from time import monotonic

import gmpy2
from flint import fmpz_mat


def log_over_four(unit, bits):
    """Compute log(unit)/4 modulo 2^bits; unit is 1 modulo 4."""
    modulus = gmpy2.mpz(1) << bits
    lift = isqrt(bits) + 1
    x = gmpy2.powmod(unit, gmpy2.mpz(1) << lift,
                      modulus << (lift + 2)) - 1
    if not x:
        return 0
    v = int(gmpy2.bit_scan1(x))
    odd = x >> v
    result = gmpy2.mpz(0)
    power = gmpy2.mpz(1)
    j = 1
    while j * v - (lift + 2) - (j.bit_length() - 1) < bits:
        power = power * odd % modulus
        twos = (j & -j).bit_length() - 1
        shift = j*v - (lift+2) - twos
        if shift < bits:
            term = (power * gmpy2.invert(j >> twos, modulus)) << shift
            result += term if j % 2 else -term
        j += 1
    return result % modulus


def check_power_five(exponent, precision):
    """Evaluate 5^exponent by a finite binomial expansion modulo 2^precision."""
    modulus = gmpy2.mpz(1) << precision
    width = isqrt(precision) + 1
    high, low = divmod(exponent, 1 << width)
    base = gmpy2.powmod(5, gmpy2.mpz(1) << width, modulus) - 1
    v = int(gmpy2.bit_scan1(base))
    unit = base >> v
    result = gmpy2.mpz(1)
    odd_part = gmpy2.mpz(1)
    valuation = 0
    for j in range(1, min(high, (precision-1)//v) + 1):
        numerator = high-j+1
        top = (numerator & -numerator).bit_length()-1
        bottom = (j & -j).bit_length()-1
        valuation += top-bottom
        odd_part = (odd_part * unit * ((numerator >> top) % modulus)
                    * gmpy2.invert(j >> bottom, modulus)) % modulus
        result += odd_part << (valuation+j*v)
    return (result * gmpy2.powmod(5, low, modulus)) % modulus


def discrete_logs(primes, bits):
    modulus = gmpy2.mpz(1) << bits
    inv = gmpy2.invert(log_over_four(5, bits), modulus)
    logs = []
    for prime in primes:
        unit = prime if prime % 4 == 1 else -prime
        log = int(log_over_four(unit, bits) * inv % modulus)
        assert check_power_five(log, bits+2) == unit % (4*modulus)
        logs.append(log)
    assert logs[primes.index(5)] == 1
    return logs


def lift_lattice(logs, bits, stride):
    dim = len(logs)
    basis = fmpz_mat(dim, dim, [int(i == j) for i in range(dim) for j in range(dim)])
    for start in range(0, bits, stride):
        step = min(stride, bits-start)
        modulus = 1 << step
        mask = (1 << (start + step)) - 1
        reduced_logs = [x & mask for x in logs]
        rows = [[int(basis[i,j]) for j in range(dim)] for i in range(dim)]
        products = [sum(a*b for a,b in zip(row, reduced_logs)) for row in rows]
        assert all(x % (1 << start) == 0 for x in products)
        residues = [(x >> start) % modulus for x in products]
        pivot = next(i for i, x in enumerate(residues) if x % 2)
        inv = pow(residues[pivot], -1, modulus)
        reference = rows[pivot]
        lifted = []
        for i, (row, value) in enumerate(zip(rows, residues)):
            if i == pivot:
                lifted.append([x * modulus for x in row])
            else:
                multiplier = value * inv % modulus
                if multiplier > modulus // 2:
                    multiplier -= modulus
                lifted.append([x-multiplier*y for x,y in zip(row, reference)])
        basis = fmpz_mat(lifted).lll(delta=0.8)
    return basis


def main():
    parser = ArgumentParser()
    parser.add_argument('limit', type=int)
    args = parser.parse_args()
    limit = args.limit
    primes = [p for p in range(3, limit+1, 2)
              if all(p % q for q in range(2, isqrt(p)+1))]
    dim = len(primes)
    s = dim+1
    L = limit.bit_length()
    exponent_bound = (16*s)**(2*(s+3))*limit*(2+dim*L)*L**dim*(2*L)
    bits = dim*(exponent_bound.bit_length()+dim+12)
    start = monotonic()
    logs = discrete_logs(primes, bits)
    print(limit, dim, bits, 'discrete logs verified', monotonic()-start, flush=True)
    basis = lift_lattice(logs, bits, max(32, 4*dim))
    print('basis reduced', monotonic()-start, flush=True)
    modulus = 1 << bits
    for i in range(dim):
        assert sum(int(basis[i,j])*logs[j] for j in range(dim)) % modulus == 0
    assert abs(int(basis.det())) == modulus
    identity = fmpz_mat(dim, dim, [modulus if i == j else 0
                                  for i in range(dim) for j in range(dim)])
    dual = basis.solve(identity, integer=True)
    assert basis*dual == identity
    largest = max(sum(abs(int(dual[i,j])) for i in range(dim)) for j in range(dim))
    assert largest*exponent_bound < modulus
    print('certified exponent bits', exponent_bound.bit_length(),
          'clearance bits', (modulus//(largest*exponent_bound)).bit_length()-1,
          'seconds', round(monotonic()-start, 2), flush=True)


if __name__ == '__main__':
    main()
