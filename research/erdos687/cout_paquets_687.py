"""Exact finite moment test for completing a prescribed prime sieve."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod


def packet_cost(positions, random_primes, packets, rate=None):
    """Return expected survivors, packets, ordered conflicts, and expected-cost bound.

    Each packet is (fresh_prime, tuple_of_positions). Its positions must
    share one residue. Each random prime deletes one uniform residue.
    """
    positions = frozenset(positions)
    random_primes = tuple(random_primes)
    random_set = set(random_primes)
    if len(random_set) != len(random_primes) or any(q < 2 for q in random_primes):
        raise ValueError("random moduli must be distinct and at least two")
    denominator = prod(random_primes)

    @lru_cache(maxsize=65536)
    def weight(points):
        return prod(q - len({u % q for u in points}) for q in random_primes)

    first = Fraction(len(positions) * prod(q - 1 for q in random_primes), denominator)
    total = 0
    conflicts = 0
    by_prime = defaultdict(list)
    by_position = defaultdict(list)
    supports = []
    masses = []
    rates = []
    closed = []
    size = None
    for p, points in packets:
        points = frozenset(points)
        if (len(points) < 2 or not points <= positions or p < 2 or
                p in random_set or len({u % p for u in points}) != 1):
            raise ValueError("invalid labeled packet")
        if size is None:
            size = len(points)
        if size != len(points):
            raise ValueError("all packets must have the same size")
        mass = weight(points)
        if not mass:
            continue
        speed = Fraction(rate(p, points)) if rate else 1
        if speed <= 0:
            raise ValueError("priorities require positive rates")
        neighbors = set(by_prime[p])
        for u in points:
            neighbors.update(by_position[u])
        degree = speed * mass
        conflicts += mass
        for i in neighbors:
            joint = weight(points | supports[i])
            conflicts += 2 * joint
            degree += rates[i] * joint
            closed[i] += speed * joint
        total += mass
        index = len(supports)
        supports.append(points)
        masses.append(mass)
        rates.append(speed)
        closed.append(degree)
        by_prime[p].append(index)
        for u in points:
            by_position[u].append(index)
    mean = Fraction(total, denominator)
    second = Fraction(conflicts, denominator)
    savings = sum(Fraction(v * m**2, denominator * d)
                  for v, m, d in zip(rates, masses, closed))
    cost = first - (size - 1) * savings if size else first
    return first, mean, second, cost


def residue_packets(positions, fresh, size=2):
    for p in fresh:
        rows = defaultdict(list)
        for n in positions:
            rows[n % p].append(n)
        for row in rows.values():
            for points in combinations(row, size):
                yield p, points
