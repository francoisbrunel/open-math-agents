"""Exact bounded-depth repair of a consecutive prime cover."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from extensions_semences_687 import first_primes


def private_possible(points, primes, eligible, owner, budget, limit=250):
    """Reject only if no budget-sized choice of other rows covers the pins."""
    rows = []
    for i in eligible:
        if i == owner:
            continue
        masks = {}
        for j, n in enumerate(points):
            residue = n % primes[i]
            masks[residue] = masks.get(residue, 0) | (1 << j)
        rows.append(list(masks.values()))
    visits = 0

    def possible(pending, available, left):
        nonlocal visits
        if not pending:
            return True
        if not left:
            return False
        visits += 1
        if visits > limit:
            return True
        need = pending.bit_count()
        threshold = (need + left - 1) // left
        maxima = []
        branches = []
        for i in available:
            best = 0
            for mask in rows[i]:
                hits = (pending & mask).bit_count()
                if hits > best:
                    best = hits
                if hits >= threshold:
                    branches.append((hits, i, mask))
            maxima.append(best)
        if sum(sorted(maxima, reverse=True)[:left]) < need:
            return False
        return any(possible(pending & ~mask, available - {i}, left - 1)
                   for _, i, mask in sorted(branches, reverse=True))

    return possible((1 << len(points)) - 1, set(range(len(rows))), budget)


def repair(primes, original, width, max_changes):
    """Return a covering assignment or exhaust every repair at this distance."""
    owners = [[] for _ in range(width)]
    for i, (p, a) in enumerate(zip(primes, original)):
        for n in range((a - 1) % p, width, p):
            owners[n].append(i)
    exact = {}
    for n, rows in enumerate(owners):
        if len(rows) <= max_changes:
            key = tuple(rows)
            exact[key] = exact.get(key, 0) | (1 << n)
    pins = [exact.get((i,), 0) for i in range(len(primes))]
    private = [[] for _ in primes]
    for n, rows in enumerate(owners):
        if len(rows) == 1:
            private[rows[0]].append(n)
    cap = [[0 if i == j else max(Counter(n % p for n in points).values(), default=0)
            for j, p in enumerate(primes)] for i, points in enumerate(private)]
    eligible = list(range(len(primes)))
    while True:
        supported = []
        for i in eligible:
            best = sorted((cap[i][j] for j in eligible if j != i), reverse=True)
            budget = max(0, max_changes - 1)
            if sum(best[:budget]) < len(private[i]):
                continue
            if (budget >= 4 and len(private[i]) >= 40 and
                    not private_possible(private[i], primes, eligible, i, budget)):
                continue
            supported.append(i)
        if supported == eligible:
            break
        eligible = supported
    allowed = sum(1 << i for i in eligible)
    capacity = {}
    for i in eligible:
        best = sorted((cap[i][j] for j in eligible if j != i), reverse=True)
        capacity[i] = [sum(best[:t]) for t in range(max_changes)]
    initial_candidates = sum(1 << i for i, pin in enumerate(pins) if not pin)
    pin_positions = [pin.bit_length() - 1 for pin in pins]
    cell_cache = {}

    def cell(i, n):
        p = primes[i]
        r = n % p
        key = (i, r)
        if key not in cell_cache:
            hits = sum(1 << v for v in range(r, width, p))
            possible = sum(1 << j for j, v in enumerate(pin_positions)
                           if v >= 0 and v % p == r)
            cell_cache[key] = hits, possible
        return cell_cache[key]

    order = sorted(eligible, key=lambda i: pins[i].bit_count())
    divisors = [[] for _ in range(width)]
    for i in eligible:
        for delta in range(primes[i], width, primes[i]):
            divisors[delta].append(i)

    def choices(missed, remaining, candidates):
        root = (missed & -missed).bit_length() - 1
        others = missed ^ (1 << root)
        if remaining == 1 and others:
            second = (others & -others).bit_length() - 1
            return [(i, root) for i in divisors[second-root] if candidates >> i & 1]
        if remaining == 1:
            result = []
            candidates &= allowed
            while candidates:
                bit = candidates & -candidates
                result.append((bit.bit_length()-1, root))
                candidates ^= bit
            return result
        n = missed.bit_count()
        if remaining < n <= 12:
            points = []
            while missed:
                bit = missed & -missed
                points.append(bit.bit_length()-1)
                missed ^= bit
            # At least one future row covers ceil(n/remaining) current holes.
            # Such a row contains a pair. Enumerate rows by prime divisors
            # of the pair difference; do not force that pair to include root.
            cells = {}
            for lower, upper in combinations(points, 2):
                for i in divisors[upper-lower]:
                    key = (i, lower % primes[i])
                    cells[key] = cells.get(key, 0) + 1
            demand = (n + remaining - 1) // remaining
            pairs = demand * (demand - 1) // 2
            return [(i, residue) for (i, residue), count in cells.items() if count >= pairs]
        return ((i, root) for i in order)

    def search(removed, uncovered_before_moves, new_hits, candidates):
        missed = uncovered_before_moves & ~new_hits
        if not missed:
            return []
        depth = len(removed)
        if depth == max_changes:
            return None
        last = depth + 1 == max_changes
        for i, root in choices(missed, max_changes-depth, candidates):
            if i in removed:
                continue
            if (pins[i] & ~new_hits).bit_count() > capacity[i][max_changes-depth-1]:
                continue
            hits, new_candidates = cell(i, root)
            if last and missed & ~hits:
                continue
            orphaned = uncovered_before_moves | pins[i]
            for size in range(1, depth + 1):
                for subset in combinations(removed, size):
                    orphaned |= exact.get(tuple(sorted((*subset, i))), 0)
            chosen = new_hits | hits
            if last and orphaned & ~chosen:
                continue
            rest = search((*removed, i), orphaned, chosen, candidates | new_candidates)
            if rest is not None:
                return [(i, (root + 1) % primes[i]), *rest]
        return None

    moves = search((), exact.get((), 0), 0, initial_candidates)
    if moves is None:
        return None
    residues = list(original)
    for i, a in moves:
        residues[i] = a
    assert all(any(n % p == a for p, a in zip(primes, residues))
               for n in range(1, width + 1))
    return residues


def main():
    args = ArgumentParser()
    args.add_argument("certificate", type=Path)
    args.add_argument("--extra", type=int, default=2)
    args.add_argument("--changes", type=int, default=3)
    args.add_argument("--output", type=Path)
    options = args.parse_args()
    index, row = next(iter(json.loads(options.certificate.read_text()).items()))
    primes = first_primes(int(index))
    width = row["Y"] + options.extra
    for shift in range(options.extra + 1):
        start = [(a + shift) % p for p, a in zip(primes, row["residues"])]
        result = repair(primes, start, width, options.changes)
        if result is None:
            print(f"shift {shift}: exhausted changes <= {options.changes}", flush=True)
            continue
        record = {index: {"x": primes[-1], "Y": width, "residues": result}}
        if options.output:
            with options.output.open("x", encoding="utf-8") as output:
                json.dump(record, output)
                output.write("\n")
        print(json.dumps(record), flush=True)
        return


if __name__ == "__main__":
    main()
