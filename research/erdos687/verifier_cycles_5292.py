"""Check every clique and odd-cycle inequality for the 5292 witness."""

import argparse
import heapq
import json
from collections import Counter
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered
from saturation_5292 import check_mixture


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def verify(seed, certificate):
    check_mixture(seed, certificate)
    den = certificate["denominator"]
    primes = first_primes(200)
    omitted = {118, 430, 1650, 3078, 3712, 4986}
    tight = set(uncovered(1, 5293, primes[:113], seed[:113])) - omitted
    rows = certificate["classes"]
    assert len({(p, r) for p, r, _ in rows}) == len(rows)
    capacities = {p: max(Counter(n % p for n in tight).values()) for p in primes[113:]}
    assert sum(capacities.values()) == len(tight)
    points = [{n for n in tight if n % p == r} for p, r, _ in rows]
    mass = [w for _, _, w in rows]
    neighbors = [0] * len(rows)
    for i, (p, _, _) in enumerate(rows):
        assert len(points[i]) == capacities[p]
        for j in range(i):
            if rows[j][0] == p or points[i] & points[j]:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i

    # Positive-support maximal cliques suffice because all masses are
    # nonnegative and all omitted variables have zero mass.
    def cliques(weight, candidates, excluded):
        assert weight <= den
        if not candidates | excluded:
            return 1
        pivot = max(set_bits(candidates | excluded),
                    key=lambda i: (candidates & neighbors[i]).bit_count())
        checked = 0
        for v in set_bits(candidates & ~neighbors[pivot]):
            checked += cliques(weight + mass[v], candidates & neighbors[v], excluded & neighbors[v])
            candidates ^= 1 << v
            excluded |= 1 << v
        return checked

    clique_count = cliques(0, (1 << len(rows)) - 1, 0)
    edges = [[(j, den - mass[i] - mass[j]) for j in set_bits(adj)]
             for i, adj in enumerate(neighbors)]
    # Every edge length is nonnegative by its clique inequality. For an
    # odd closed walk, length >= den is precisely its scaled inequality.
    # A walk containing a zero-mass vertex automatically passes: the
    # remaining even number of positions can be paired along walk edges.
    for start in range(len(rows)):
        dist = {(start, 0): 0}
        queue = [(0, start, 0)]
        while queue:
            length, i, parity = heapq.heappop(queue)
            if length != dist[i, parity]:
                continue
            assert i != start or parity == 0
            for j, cost in edges[i]:
                assert cost >= 0
                dest = (j, parity ^ 1)
                candidate = length + cost
                if candidate < dist.get(dest, den):
                    dist[dest] = candidate
                    heapq.heappush(queue, (candidate, *dest))
    print(f"All clique and odd-cycle inequalities hold ({clique_count} maximal positive-support cliques).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=Path("Couverture1223_5247.json"))
    parser.add_argument("--witness", type=Path, default=Path("FractionnaireCycles5292.json"))
    args = parser.parse_args()
    seed = json.loads(args.seed.read_text(encoding="utf-8"))["200"]["residues"]
    verify(seed, json.loads(args.witness.read_text(encoding="ascii")))
