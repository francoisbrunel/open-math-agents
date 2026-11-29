"""Exact small-wheel checks for a completely adaptive prefix and suffix."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from rangs_multiplicites_687 import primes_up_to


def projected_wheel(x, middle, heights):
    primes = primes_up_to(x)
    period = prod(primes)
    middle_period = prod(middle)
    unit = bytearray([1]) * period
    for p in primes:
        unit[::p] = bytes(period // p)
    projected = {h: bytearray(middle_period) for h in heights}
    gap = 0
    for n in range(period + max(heights)):
        gap = 0 if unit[n % period] else gap + 1
        for h in heights:
            if gap >= h:
                projected[h][(n - h) % middle_period] = 1
    return {h: set(i for i, yes in enumerate(bits) if yes) for h, bits in projected.items()}


def direct(x, middle, heights):
    primes = primes_up_to(x)
    limit = max(heights)
    rows = [[sum(1 << (n - 1) for n in range(1, limit + 1) if n % p == r)
             for r in range(p)] for p in primes]
    marked = {h: set() for h in heights}
    m = prod(middle)
    shifts = {tuple((-b) % p for p in middle): b for b in range(m)}
    for choices in product(*(range(p) for p in primes)):
        covered = 0
        for options, r in zip(rows, choices):
            covered |= options[r]
        shift = shifts[tuple(choices[primes.index(p)] for p in middle)]
        for h in heights:
            if (covered + 1) & ((1 << h) - 1) == 0:
                marked[h].add(shift)
    return marked


def verify_pair_law(u):
    indices = range(len(u))
    b = max(u)
    law = {}
    ordinary = {}
    for size in range(len(u) + 1):
        for group in combinations(indices, size):
            g = frozenset(group)
            weight = b ** 2 * prod(u[i] / b if i in g else 1 - u[i] / b for i in indices)
            if len(g) == 1:
                weight += (1 - b) * u[group[0]]
            law[g] = weight
            ordinary[g] = prod(u[i] if i in g else 1 - u[i] for i in indices)
    full = frozenset()
    assert law[full] == 0
    total = sum(law.values())
    assert total == sum(u) - b * (sum(u) - b)
    if total < 1:
        law[full] = 1 - total
    else:
        ordinary[full] = 0
        lower = sum(ordinary.values())
        mix = (1 - lower) / (total - lower)
        law = {g: mix * law[g] + (1 - mix) * ordinary[g] for g in law}
    assert min(law.values()) >= 0 and sum(law.values()) == 1
    for size in (1, 2):
        for group in combinations(indices, size):
            assert sum(v for g, v in law.items() if set(group) <= g) == prod(u[i] for i in group)
    return law[full]


if __name__ == "__main__":
    for x, block, heights in [(11, [3, 5], (10, 11, 12, 13, 14)),
                               (13, [5, 7], (15, 17, 19, 21, 22))]:
        marked = projected_wheel(x, block, heights)
        assert marked == direct(x, block, heights)
        print(x, block, {h: Fraction(len(shifts), prod(block)) for h, shifts in marked.items()})
    for primes in ([3, 5, 7], [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]):
        print("minimum empty mass", primes, verify_pair_law([Fraction(1, p) for p in primes]))
