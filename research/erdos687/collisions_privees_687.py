"""Check private-point collisions on exact primorial gaps and a large certificate."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path
import json

from extensions_semences_687 import first_primes


def exact_gaps(primes):
    period = prod(primes)
    coprime = bytearray([1]) * period
    for p in primes:
        coprime[::p] = bytes(period // p)
    last = -1  # -1 is coprime, and closes the preceding period.
    best, starts = 0, []
    for right, survives in enumerate(coprime):
        if survives:
            length = right - last - 1
            if length > best:
                best, starts = length, []
            if length == best:
                starts.append(last)
            last = right
    return best, starts


def measure(primes, rows, height):
    owners = [set() for _ in range(height + 1)]
    for p, r in zip(primes, rows):
        for n in range((r - 1) % p + 1, height + 1, p):
            owners[n].add(p)
    assert all(owners[1:])
    assert all(h % p != r for h in (0, height + 1) for p, r in zip(primes, rows))
    private = defaultdict(list)
    shared = set()
    for n, who in enumerate(owners[1:], 1):
        if len(who) == 1:
            private[next(iter(who))].append(n)
        elif len(who) <= 3:
            shared.add(frozenset(who))
    singleton = {p: ns[0] for p, ns in private.items() if len(ns) == 1}
    counts = Counter()
    for p in singleton:
        buckets = defaultdict(list)
        for q, point in singleton.items():
            if q != p:
                buckets[point % p].append(q)
        for bucket in buckets.values():
            for q, r in combinations(bucket, 2):
                support = frozenset((p, q, r))
                double = any(frozenset(pair) in shared for pair in combinations(support, 2))
                case = "double" if double else "triple" if support in shared else "repair"
                counts[case] += 1
        for h in (0, height + 1):
            for q in buckets[h % p]:
                case = "end_double" if frozenset((p, q)) in shared else "end_repair"
                counts[case] += 1
    return len(singleton), counts


def exact_support_windows(primes, rows, height, z):
    early = [(p, r) for p, r in zip(primes, rows) if p <= z]
    by_support = defaultdict(list)
    for d in range(2, z + 1):
        by_support[tuple(p for p, _ in early if d % p == 0)].append(d)
    late_owners = [[] for _ in range(height + 1)]
    for p, r in zip(primes, rows):
        if p > z:
            for n in range((r - 1) % p + 1, height + 1, p):
                late_owners[n].append(p)
    checked = maximum = 0
    for center in range(height - z + 1):
        support = tuple(p for p, r in early if center % p != r)
        offsets = by_support.get(support, [])
        flat = [p for d in offsets for p in late_owners[center+d]]
        assert all(late_owners[center+d] for d in offsets)
        assert len(flat) == len(set(flat))
        checked += len(offsets)
        maximum = max(maximum, len(offsets))
    return checked, maximum


def period_counts(primes, rows):
    z = primes[-1]
    radical = [1] * (z + 1)
    phi_radical = [1] * (z + 1)
    for p in primes:
        for d in range(p, z + 1, p):
            radical[d] *= p
            phi_radical[d] *= p - 1
    periods = {r: phi_radical[r] for r in radical[2:]}
    multiplicity = Counter(radical[2:])
    seen = Counter()
    locations = []
    period = prod(primes)
    for center in range(period):
        support = prod(p for p, a in zip(primes, rows) if center % p != a)
        if support in periods:
            seen[support] += 1
            locations.append(center)
    assert seen == periods
    incidences = sum(count * multiplicity[r] for r, count in seen.items())
    assert incidences == sum(phi_radical[2:])
    gaps = [b - a for a, b in zip(locations, locations[1:] + [period + locations[0]])]
    assert max(gaps) == 2 * (period // max(periods))
    return sum(seen.values()), incidences, max(gaps)


if __name__ == "__main__":
    for k in range(2, 9):
        primes = first_primes(k)
        height, starts = exact_gaps(primes)
        counts = Counter()
        for left in starts:
            _, local = measure(primes, [(-left) % p for p in primes], height)
            assert local["repair"] == local["end_repair"] == 0
            counts.update(local)
        print(f"x={primes[-1]}, Y={height}, maximizers={len(starts)}, collisions={dict(counts)}")
    data = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    singleton, counts = measure(first_primes(200), data["residues"], data["Y"])
    print(f"x=1223, H={data['Y']}, singleton primes={singleton}, collisions={dict(counts)}")
    primes = first_primes(6)
    _, near = measure(primes, [(-1583) % p for p in primes], 7)
    assert near["triple"] == 2
    print("At x=13, the seven-site example has two collisions with only a triple witness.")
    primes = first_primes(8)
    for rows in product((0, 1), repeat=len(primes)):
        if len(set(rows)) < 2:
            continue
        s = min(p for p, r in zip(primes, rows) if r == 1)
        t = min(p for p, r in zip(primes, rows) if r == 0)
        missed = [n for n in range(1 - t, s + 1)
                  if all(n % p != r for p, r in zip(primes, rows))]
        assert missed == [1 - t, s]
    print("Checked both endpoints for all 254 nonconstant colourings through 19.")
    for z in (3, 5, 7, 11, 17, 31, 47):
        count, largest = exact_support_windows(first_primes(200), data["residues"], data["Y"], z)
        print(f"z={z}: {count} exact-support offsets, largest group={largest}")
    for k in range(2, 7):
        ps = first_primes(k)
        centers, offsets, gap = period_counts(ps, data["residues"][:k])
        print(f"z={ps[-1]}: {centers} contributing centers, {offsets} incidences, largest gap {gap}")
