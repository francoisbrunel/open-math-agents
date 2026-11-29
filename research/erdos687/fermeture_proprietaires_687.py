"""Lower bounds for the size of an optimal partial sieve, using exact hit signatures."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import json

from extensions_semences_687 import first_primes


def signatures(height, primes, residues, prefix):
    counts = Counter()
    for n in range(1, height + 1):
        if all(n % p != r for p, r in zip(primes[:prefix], residues[:prefix])):
            owners = frozenset(p for p, r in zip(primes[prefix:], residues[prefix:]) if n % p == r)
            counts[owners] += 1
    assert not counts[frozenset()], "the supplied profile must cover the interval"
    return counts


def forced(counts, weights, maximum):
    known = set()
    rounds = []
    while True:
        residual = Counter()
        for owners, count in counts.items():
            residual[owners - known] += count
        new = set()
        for owners, count in residual.items():
            if owners and (maximum + count) * prod(weights[p] for p in owners) > maximum:
                new.update(owners)
        if not new:
            return residual[frozenset()], rounds
        rounds.append(len(new))
        known.update(new)


def minimum_size(counts, weights):
    low, high = 0, sum(counts.values())
    while low < high:
        middle = (low + high) // 2
        if forced(counts, weights, middle)[0] > middle:
            low = middle + 1
        else:
            high = middle
    return low


def exact(counts, weights):
    primes = sorted(weights)
    best, minimum = Fraction(0), sum(counts.values())
    for size in range(len(primes) + 1):
        for rows in combinations(primes, size):
            chosen = frozenset(rows)
            stock = sum(count for owners, count in counts.items() if owners <= chosen)
            score = stock * prod(weights[p] for p in chosen)
            if score > best:
                best, minimum = score, stock
            elif score == best:
                minimum = min(minimum, stock)
    return minimum


def strongest_multiplier(counts, primes):
    """Certify the singleton upper limit, when disjoint integral quotas suffice."""
    sites = [owners for owners, count in counts.items() for _ in range(count)]
    rows = {p: [n for n, owners in enumerate(sites) if p in owners] for p in primes}
    numerator = min(p * len(neighbors) for p, neighbors in rows.items())
    slots = []
    for p in primes:
        slots.extend([p] * ((numerator + p - 1) // p))
    occupied = {}

    def assign(slot, seen):
        for n in rows[slots[slot]]:
            if n in seen:
                continue
            seen.add(n)
            if n not in occupied or assign(occupied[n], seen):
                occupied[n] = slot
                return True
        return False

    order = sorted(range(len(slots)), key=lambda i: len(rows[slots[i]]))
    if not all(assign(slot, set()) for slot in order):
        return None
    assert set(occupied.values()) == set(order)
    assert all(slots[slot] in sites[n] for n, slot in occupied.items())
    return Fraction(numerator, len(sites)), len(slots)


if __name__ == "__main__":
    small = first_primes(6)
    # All extrema for these small wheels are independently enumerable.
    checked = 0
    multipliers = 0
    for offset in range(1000):
        residues = [(-offset) % p for p in small]
        height = 0
        while any((height + 1) % p == r for p, r in zip(small, residues)):
            height += 1
        if height < 7:
            continue
        for cut in (1, 2):
            counts = signatures(height, small, residues, cut)
            for k in (1, 2):
                weights = {p: 1 - Fraction(k, p) for p in small[cut:]}
                assert minimum_size(counts, weights) <= exact(counts, weights)
                checked += 1
            tail = small[cut:]
            certified = strongest_multiplier(counts, tail) if counts else None
            if certified and certified[0] < min(tail):
                k, _ = certified
                total = sum(counts.values())
                for size in range(len(tail) + 1):
                    for group in combinations(tail, size):
                        union = sum(v for owners, v in counts.items() if owners.intersection(group))
                        assert union >= total * (1 - prod(1 - k / p for p in group))
                multipliers += 1
    print(checked, "small-wheel bounds checked against all row subsets")
    print(multipliers, "sharp multipliers checked on every subfamily")
    data = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    primes = first_primes(200)
    for prefix in (20, 50, 100, 150, 175):
        counts = signatures(data["Y"], primes, data["residues"], prefix)
        print("sharp multiplier and disjoint sites", prefix, strongest_multiplier(counts, primes[prefix:]))
        for k in (2, 8, 32):
            weights = {p: 1 - Fraction(k, p) for p in primes[prefix:]}
            bound = minimum_size(counts, weights)
            witness = forced(counts, weights, bound - 1) if bound else (0, [])
            print(prefix, k, sum(counts.values()), bound, witness)
