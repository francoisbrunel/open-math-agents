"""Exact checks of prime layers, their local weights and the finite sieve denominator."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from extensions_semences_687 import first_primes, uncovered


def factor(n):
    factors = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def verify_layers(x, w, height, anchor, early):
    primes = [p for p in first_primes(x) if p <= x]
    assert set(early) == {p for p in primes if p <= w}
    residues = [early.get(p, anchor % p) for p in primes]
    exceptional = {p for p, r in early.items() if r != anchor % p}
    remaining = set(uncovered(1, height+1, primes, residues))
    found = set()
    for n in range(1, height+1):
        v = abs(n-anchor)
        if not v:
            continue
        assert v <= x*x
        if any(n % p == r for p, r in early.items()):
            continue
        fs = factor(v)
        large = [p for p in fs if p > x]
        assert len(large) <= 1
        if all(p in exceptional or p > x for p in fs):
            found.add(n)
    assert remaining == found
    return len(found)


def denominator(D, exception, omitted):
    actual = Q(0)
    for n in range(1, D+1):
        fs = factor(n)
        if len(set(fs)) != len(fs) or omitted in fs:
            continue
        actual += prod(Q(2,p-2) if p in exception else Q(1,p-1) for p in fs)
    harmonic = [Q(0)]
    for n in range(1, D+1):
        harmonic.append(harmonic[-1]+Q(1,n))
    lower = Q(0)
    for k in range(len(exception)+1):
        for subset in combinations(exception, k):
            lower += harmonic[D//prod(subset)] * prod(Q(1,p-2) for p in subset)
    lower *= Q(omitted-1, omitted)
    assert actual >= lower
    return actual, lower


def truncation(primes, T):
    direct = Q(0)
    for m in range(1, T+1):
        fs = set(factor(m))
        if fs <= set(primes):
            direct += Q(1,m)*prod(Q(p-2,p-1) for p in primes if p not in fs)
    exponents = [(1,Q(1))]
    for p in primes:
        terms = [(1,Q(p-2,p-1))]
        power = p
        while power <= T:
            terms.append((power,Q(1,power)))
            power *= p
        exponents = [(a*b, wa*wb) for a,wa in exponents for b,wb in terms if a*b <= T]
    assert sum(v for _,v in exponents) == direct <= 1
    return direct


def check_harmonic_law(w):
    """Convolve the geometric multiplier with its Bernoulli correction."""
    primes = [p for p in first_primes(w) if p <= w]
    correction = {1: Q(1)}
    for p in primes:
        chance = Q(1, (p-1)**2)
        keep = {k: v*(1-chance) for k,v in correction.items()}
        # Dropped products exceed every threshold in this check.
        for k,v in correction.items():
            if k*p <= w:
                keep[k*p] = keep.get(k*p, Q(0))+v*chance
        correction = keep
    ordinary = prod(Q(p-1,p) for p in primes)
    harmonic = [Q(0)]
    for k in range(1,w+1):
        harmonic.append(harmonic[-1]+Q(1,k))
    for t in range(1,w+1):
        mixed = ordinary*sum(v*harmonic[t//k] for k,v in correction.items())
        assert mixed == truncation(primes,t)


def check_distinct_reserve():
    primes = [p for p in first_primes(47) if p <= 47]
    early = [p for p in primes if p <= 5]
    anchored = [p for p in primes if 5 < p <= 17]
    reserve = [p for p in primes if p > 17]
    best = 0
    for values in product(*(range(p) for p in early)):
        rows = [*values, *([0]*len(anchored))]
        holes = uncovered(1, 300, early+anchored, rows)
        height = holes[len(reserve)]-1
        assert not uncovered(1, height+1, primes, rows+holes[:len(reserve)])
        best = max(best, height)
    assert best == 61


if __name__ == "__main__":
    cases = [verify_layers(31, 5, 959, anchor, dict(zip((2,3,5), rs)))
             for anchor in (0,127,480,959) for rs in product(range(2), range(3), range(5))]
    print(f"{len(cases)} complete layer classifications; uncovered counts {min(cases)}..{max(cases)}.")
    for D in (12, 50, 120, 200):
        for exc, omitted in (((),7), ((3,5,11),13), ((5,7,19),3)):
            denominator(D, exc, omitted)
    mass = truncation((2,3,5,11), 1000)
    print(f"12 rational sieve bounds; retained multiplier mass {float(mass):.8f}.")
    check_harmonic_law(47)
    print("47 exact comparisons with the independent geometric and Bernoulli law.")
    check_distinct_reserve()
    print("Distinct-prime reserve at x=47, z=17, w=5: exact restricted maximum 61.")
