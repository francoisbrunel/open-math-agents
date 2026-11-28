"""Repair a one-hole window by releasing its singleton rows and a few other rows."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def complete(points, primes):
    if len(points) <= len(primes):
        return {p: n % p for p, n in zip(primes, points)}
    merges = []
    savings = []
    for p in primes:
        rows = defaultdict(list)
        for n in points:
            rows[n % p].append(n)
        saving = max(map(len, rows.values())) - 1
        savings.append(saving)
        merges.extend((len(row), p, r, row) for r, row in rows.items() if len(row) >= 2)
    if len(primes) + sum(savings) < len(points):
        return None
    for _, p, r, row in sorted(merges, reverse=True):
        rest = tuple(n for n in points if n not in row)
        result = complete(rest, tuple(q for q in primes if q != p))
        if result is not None:
            result[p] = r
            return result
    return None


def repair(primes, residues, start, height, extra_limit, max_private):
    owners = {n: tuple(p for p, r in zip(primes, residues) if n % p == r)
              for n in range(start, start+height)}
    private = defaultdict(int)
    for labels in owners.values():
        if len(labels) == 1:
            private[labels[0]] += 1
    reserve = tuple(p for p in primes if private[p] <= 1)
    reserve_set = set(reserve)
    options = [p for p in primes if 2 <= private[p] <= max_private]
    needs = defaultdict(list)
    for n, labels in owners.items():
        other = tuple(p for p in labels if p not in reserve_set)
        if len(other) <= extra_limit:
            needs[other].append(n)
    tested = 0
    for k in range(extra_limit+1):
        for extra in combinations(options, k):
            tested += 1
            points = [n for j in range(k+1) for subset in combinations(extra, j)
                      for n in needs.get(subset, ())]
            selected = complete(tuple(points), reserve+extra)
            if selected is None:
                continue
            result = [selected.get(p, r) for p, r in zip(primes, residues)]
            assert not uncovered(start, start+height, primes, result)
            return result, tested
    return None, tested


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", type=int, default=3)
    parser.add_argument("--max-private", type=int, default=2)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    primes = first_primes(200)
    seed = json.loads(Path("Couverture1223_5261.json").read_text())["200"]["residues"]
    for start in (1, 0):
        result, tested = repair(primes, seed, start, 5262, args.extra, args.max_private)
        print(f"start {start}: {tested} reserve families, success={result is not None}", flush=True)
        if result is not None:
            left = start - 1
            while any(left % p == r for p, r in zip(primes, result)):
                left -= 1
            right = start + 5262
            while any(right % p == r for p, r in zip(primes, result)):
                right += 1
            result = [(r-left) % p for p, r in zip(primes, result)]
            height = right-left-1
            assert not uncovered(1, height+1, primes, result)
            print(f"New covered length {height}.")
            if args.output:
                with args.output.open("x", encoding="ascii") as out:
                    json.dump({"200": {"x": 1223, "Y": height, "residues": result}}, out)
            break
