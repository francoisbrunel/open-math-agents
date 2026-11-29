"""Exact search for h sites in j residue rows by representative exterior powers."""
from collections import defaultdict
from itertools import combinations, product
from math import isqrt


def field_size(n):
    p = max(2, n + 1)
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


class Basis:
    def __init__(self, prime):
        self.prime = prime
        self.pivots = {}
        self.witnesses = []

    def insert(self, vector, witness):
        reduced = list(vector)
        for index, entry in enumerate(reduced):
            if not entry:
                continue
            pivot = self.pivots.get(index)
            if pivot is None:
                inv = pow(entry, -1, self.prime)
                self.pivots[index] = [v * inv % self.prime for v in reduced]
                self.witnesses.append((vector, witness))
                return
            for i in range(index, len(reduced)):
                reduced[i] = (reduced[i] - entry * pivot[i]) % self.prime

    def merge(self, other):
        for vector, witness in other.witnesses:
            self.insert(vector, witness)


class MomentCurve:
    def __init__(self, sites, height):
        self.prime = field_size(len(sites))
        self.height = height
        self.points = {n: [pow(i, j, self.prime) for j in range(height)]
                       for i, n in enumerate(sites, start=1)}
        masks = [[sum(1 << i for i in group)
                  for group in combinations(range(height), d)] for d in range(height + 1)]
        self.steps = []
        for d in range(height):
            positions = {mask: i for i, mask in enumerate(masks[d + 1])}
            moves = []
            for i, mask in enumerate(masks[d]):
                for j in range(height):
                    if not mask & (1 << j):
                        sign = (-1) ** (mask >> (j + 1)).bit_count()
                        moves.append((i, j, sign, positions[mask | (1 << j)]))
            self.steps.append((len(positions), moves))

    def append(self, degree, vector, site):
        length, moves = self.steps[degree]
        out = [0] * length
        point = self.points[site]
        for i, j, sign, target in moves:
            out[target] += sign * vector[i] * point[j]
        return [v % self.prime for v in out]

    def layers(self):
        return [Basis(self.prime) for _ in range(self.height + 1)]


def packets(sites, primes, row_limit, height):
    """Return distinct (prime, site) hits with at most row_limit distinct primes."""
    sites = tuple(sorted(set(sites)))
    if height == 0:
        return ()
    if height > len(sites) or not row_limit:
        return None
    curve = MomentCurve(sites, height)
    states = [curve.layers() for _ in range(row_limit + 1)]
    states[0][0].insert([1], ())
    for index, p in enumerate(primes):
        rows = defaultdict(list)
        for n in sites:
            rows[n % p].append(n)
        for used in range(min(index, row_limit - 1), -1, -1):
            for row in rows.values():
                local = curve.layers()
                for d in range(height):
                    local[d].merge(states[used][d])
                for n in row:
                    for d in range(height - 1, -1, -1):
                        for vector, history in local[d].witnesses:
                            extended = curve.append(d, vector, n)
                            local[d + 1].insert(extended, history + ((p, n),))
                if local[height].witnesses:
                    witness = local[height].witnesses[0][1]
                    assert len({n for _, n in witness}) == height
                    assert len(dict((q, n % q) for q, n in witness)) <= row_limit
                    assert all(n % q == m % q for q, n in witness for r, m in witness if q == r)
                    return witness
                for d in range(1, height):
                    states[used + 1][d].merge(local[d])
    return None


def complete(sites, primes):
    """Exact compressed completion decision in the range 0 <= excess <= reserve."""
    sites = set(sites)
    primes = tuple(primes)
    excess = max(0, len(sites) - len(primes))
    if excess > len(primes):
        raise ValueError("more than two sites per available prime")
    witness = packets(sites, primes, excess, 2 * excess)
    if witness is None:
        return None
    values = {p: n % p for p, n in witness}
    remaining = sorted(n for n in sites if all(n % p != r for p, r in values.items()))
    free = [p for p in primes if p not in values]
    assert len(remaining) <= len(free)
    values.update((p, n % p) for p, n in zip(free, remaining))
    assert all(any(n % p == r for p, r in values.items()) for n in sites)
    return values


def obstruction_two(sites, primes):
    """Classify a failed two-savings instance with pair products above 2*diameter."""
    sites = sorted(set(sites))
    assert len(sites) == len(primes) + 2
    assert all(2 * (sites[-1] - sites[0]) < p * q for p, q in combinations(primes, 2))
    edges = []
    for p in primes:
        rows = defaultdict(list)
        for n in sites:
            rows[n % p].append(n)
        for row in rows.values():
            if len(row) >= 3:
                return "complete"
            if len(row) == 2:
                edges.append((p, frozenset(row)))
    if any(p != q and e.isdisjoint(f) for (p, e), (q, f) in combinations(edges, 2)):
        return "complete"
    if not edges:
        return "no edges"
    if len({p for p, _ in edges}) == 1:
        return "one prime"
    if set.intersection(*(set(e) for _, e in edges)):
        return "star"
    vertices = set.union(*(set(e) for _, e in edges))
    assert len(vertices) in (3, 4) and len(edges) <= 5
    return "triangle" if len(vertices) == 3 else f"four sites, {len(edges)} edges"


def replay():
    from random import Random
    from pathlib import Path
    import json
    from rangs_multiplicites_687 import primes_up_to

    rng = Random(687)
    passed = 0
    for _ in range(175):
        primes = rng.sample([2, 3, 5, 7, 11], rng.randrange(1, 5))
        sites = rng.sample(range(1, 33), rng.randrange(0, 2 * len(primes) + 1))
        exact = any(all(any(n % p == r for p, r in zip(primes, residues)) for n in sites)
                    for residues in product(*(range(p) for p in primes)))
        assert (complete(sites, primes) is not None) == exact
        passed += 1
    print(f"{passed} compressed decisions checked against exhaustive enumeration")
    sites = [1, 7, 187, 259, 445]
    primes = [31, 37, 43]
    assert obstruction_two(sites, primes) == "four sites, 5 edges"
    assert complete(sites, primes) is None
    print("five-edge admissible obstruction checked")

    source = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    primes = primes_up_to(source["x"])
    fixed = {p: r for p, r in zip(primes, source["residues"])}
    singleton_rows = {821, 941, 983, 1117}
    for fresh, height in [((), 5262), ((1229,), 5272), ((1229, 1231), 5290)]:
        free = sorted(singleton_rows.union(fresh))
        sites = [n for n in range(1, height + 1)
                 if all(n % p != r for p, r in fixed.items() if p not in singleton_rows)]
        possible = complete(sites, free) is not None
        print(f"H={height}, free rows={len(free)}, holes={len(sites)}, feasible={possible}")


if __name__ == "__main__":
    replay()
