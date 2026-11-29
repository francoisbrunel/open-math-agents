"""Construct a pair of signed prime rows from a gap in a protected sieve."""

from fractions import Fraction
from math import isqrt, prod


def prime(n):
    return n == 2 or n > 2 and n % 2 == 1 and all(
        n % d for d in range(3, isqrt(n) + 1, 2)
    )


def next_prime(n):
    candidate = n + 1
    while not prime(candidate):
        candidate += 1
    return candidate


def dense_phase(primes, k):
    offsets = list(range(-k, k + 1))
    phase, period = 0, 1
    for p in primes:
        scores = [sum((d+i) % p not in (1,p-1) for i in offsets) for d in range(p)]
        d = max(range(p), key=scores.__getitem__)
        offsets = [i for i in offsets if (d+i) % p not in (1,p-1)]
        phase += period * ((d-phase) * pow(period,-1,p) % p)
        period *= p
    return phase, len(offsets)


def example(z):
    primes = [p for p in range(3,z+1) if prime(p)]
    m = prod(primes)
    p = next_prime(8*m)
    q = next_prime(p)
    period = p*q
    k = (z-5)//2
    inverse = pow(period,-1,m)
    high, count = dense_phase(primes,k)
    low = 4+k
    density = prod(Fraction(r-2,r) for r in primes)
    assert count >= (2*k+1)*density
    half = pow(2,-1,m)
    s = (q*(high-low)*half-1) % m + 1
    t = 2*m + (p*(high+low)*half-1) % m + 1
    u, v = t*q+s*p, t*q-s*p
    assert 0 < v < u < period//2 and u % p == v % p and (u+v) % q == 0
    assert u % p and u % q

    def weight(n):
        return int(all(n % r not in (1,r-1) for r in primes))

    assert sum(weight(low+i) for i in range(-k,k+1)) == 0
    assert sum(weight(high+i) for i in range(-k,k+1)) == count
    results = []
    for remainder in [0,period//2,period-1]:
        height = k*period + remainder
        def hits(residue):
            return sum(weight(n*inverse) for n in range(residue,height+1,period))
        observed = hits(u) + hits(period-u) - hits(v) - hits(period-v)
        assert abs(observed-count) <= 1
        if remainder == period//2:
            assert observed == count
        results.append((height,observed))
    print(f"z={z} p={p} q={q} window={2*k+1} counts={count},0 H/correlation={results}")


if __name__ == "__main__":
    for cutoff in (11,19,23,31):
        example(cutoff)
