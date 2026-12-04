"""Extend an interval using whole residue classes and a common singleton budget."""
import argparse
from collections import defaultdict
from math import prod
from pathlib import Path
from random import Random

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

from elimination_terminale_687 import extended_certificate, read_witness


def solve_rows(anchor, primes, free, height, budget, *, change=False, rng=None):
    fixed = [p for p in primes if p not in free]
    stock = set(range(1, height + 1))
    for p in fixed:
        stock.difference_update(range(anchor % p, height + 1, p))
    sites = sorted(stock)
    clauses, warm, options = [], [], {}
    literals = {n: [] for n in sites}
    singleton = {n: i for i, n in enumerate(sites, 1)}
    used = {p: len(sites) + i for i, p in enumerate(sorted(free), 1)}
    top = len(sites) + len(free)

    def atmost(lits, bound, encoding):
        nonlocal top
        if len(lits) <= bound:
            return
        cnf = CardEnc.atmost(lits=lits, bound=bound, top_id=top, encoding=encoding)
        clauses.extend(cnf.clauses)
        top = cnf.nv

    for p in sorted(free):
        cells = defaultdict(list)
        for n in sites:
            cells[n % p].append(n)
        choices = []
        for residue, group in cells.items():
            if len(group) < 2:
                continue
            top += 1
            choices.append(top)
            options[top] = (p, residue)
            warm.append(top if residue == anchor % p else -top)
            clauses.append([-top, used[p]])
            for n in group:
                literals[n].append(top)
        atmost(choices, 1, EncType.seqcounter)
    clauses.extend([singleton[n], *literals[n]] for n in sites)
    if change:
        clauses.append([var for var, (p, r) in options.items() if r != anchor % p])
    atmost([*singleton.values(), *used.values()], len(free), EncType.cardnetwrk)
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        solver.set_phases(warm)
        solver.conf_budget(budget)
        if solver.solve_limited() is not True:
            return None
        rows = dict(options[var] for var in solver.get_model() if var in options)
    left = [n for n in sites if all(n % p != r for p, r in rows.items())]
    spare = sorted(free - rows.keys())
    assert len(left) <= len(spare)
    if rng is not None:
        rng.shuffle(spare)
    rows.update((p, n % p) for p, n in zip(spare, left))
    for p in spare[len(left):]:
        rows[p] = anchor % p
    assert all(any(n % p == r for p, r in rows.items()) for n in sites)
    return fixed, rows


def search(anchor, primes, free, height, budget):
    solution = solve_rows(anchor, primes, free, height, budget)
    if solution is None:
        return None
    fixed, rows = solution
    return extended_certificate(anchor, primes, fixed, rows, height)


def walk(source, trials, budget):
    initial, primes = read_witness(source)
    height = int(source.stem.rsplit('_', 1)[1])
    modulus = prod(primes)
    lifts = {p: (modulus//p) * pow(modulus//p, -1, p) for p in primes}
    rng = Random(62991583)
    anchor = initial
    moved = 0
    for trial in range(trials):
        if trial % 32 == 0:
            anchor = initial
        owners = [[] for _ in range(height+1)]
        for p in primes:
            for n in range(anchor%p, height+1, p):
                owners[n].append(p)
        private = defaultdict(int)
        for group in owners[1:]:
            if len(group) == 1:
                private[group[0]] += 1
        ranked = sorted(primes, key=lambda p: private[p] + rng.random()*rng.choice((2,3,5)))
        free = set(ranked[:rng.choice((28,40,52,64))])
        origin = rng.choice((0,0,0,0,-1,1,-2,2))
        rotated = anchor-origin
        solution = solve_rows(rotated, primes, free, height, budget, change=True, rng=rng)
        if solution is None:
            continue
        fixed, rows = solution
        anchor = (rotated + sum((r-rotated%p)*lifts[p] for p,r in rows.items()))%modulus
        moved += 1
        if any(anchor%p == n%p for p in primes for n in (0,height+1)):
            name, code = extended_certificate(rotated, primes, fixed, rows, height)
            dest = Path(name+'.lean')
            if not dest.exists():
                dest.write_text(code, encoding='utf-8')
            print(f'{name} after {moved} verified neutral moves, trial {trial+1}', flush=True)
            return
    print(f'{moved} verified neutral moves in {trials} trials; no extension')


def small_completion(sites, labels, rng):
    """Multi-hit rows can be chosen first, then all remaining sites singly."""
    if len(sites) <= len(labels):
        labels = list(labels)
        rng.shuffle(labels)
        return {p: n % p for p, n in zip(labels, sorted(sites))}
    choices = []
    for p in labels:
        cells = defaultdict(set)
        for n in sites:
            cells[n % p].add(n)
        choices.extend((p, r, group) for r, group in cells.items() if len(group) > 1)
    rng.shuffle(choices)
    for p, r, group in choices:
        tail = small_completion(sites - group, labels - {p}, rng)
        if tail is not None:
            tail[p] = r
            return tail
    return None


def shuffle_singletons(source, trials):
    initial, primes = read_witness(source)
    height = int(source.stem.rsplit('_', 1)[1])
    modulus = prod(primes)
    lifts = {p: (modulus//p) * pow(modulus//p, -1, p) for p in primes}
    rng = Random(15836299)
    anchor = initial
    moved = 0
    for trial in range(trials):
        if trial % 500 == 0:
            anchor = initial
        rows = {p: range((anchor-1)%p+1, height+1, p) for p in primes}
        counts = [0]*(height+1)
        for row in rows.values():
            for n in row:
                counts[n] += 1
        order = primes.copy()
        rng.shuffle(order)
        order.sort(key=lambda p: sum(counts[n] == 1 for n in rows[p]))
        free, sites = set(), set()
        slack = rng.randrange(3)
        for p in order:
            lost = [n for n in rows[p] if counts[n] == 1]
            if len(lost) > 3 or len(sites)+len(lost) > len(free)+1+slack:
                continue
            free.add(p)
            sites.update(lost)
            for n in rows[p]:
                counts[n] -= 1
            if len(free) == 16:
                break
        fixed = [p for p in primes if p not in free]
        for n in (height+1, 0, None):
            target = sites
            if n is not None and not any((anchor-n)%p == 0 for p in fixed):
                target = sites | {n}
            new = small_completion(target, free, rng)
            if new is None:
                continue
            for p in free-new.keys():
                new[p] = anchor%p
            if n is not None:
                name, code = extended_certificate(anchor, primes, fixed, new, height)
                dest = Path(name+'.lean')
                if not dest.exists():
                    dest.write_text(code, encoding='utf-8')
                print(f'{name} after {moved} singleton shuffles, trial {trial+1}', flush=True)
                return
            updated = (anchor + sum((r-anchor%p)*lifts[p] for p,r in new.items()))%modulus
            moved += updated != anchor
            anchor = updated
            break
    print(f'{moved} singleton shuffles in {trials} trials; no extension')


def run(source, trials, budget):
    anchor, primes = read_witness(source)
    height = int(source.stem.rsplit('_', 1)[1])
    owners = [[] for _ in range(height + 1)]
    for p in primes:
        for n in range(anchor % p, height + 1, p):
            owners[n].append(p)
    private = defaultdict(int)
    for group in owners[1:]:
        if len(group) == 1:
            private[group[0]] += 1
    rng = Random(1583687)
    for trial in range(trials):
        count = (32, 48, 64, 80)[trial % 4]
        ranked = sorted(primes, key=lambda p: private[p] + rng.random() * (1 + trial % 3))
        origin = (0, -1, 2, -3, 5, -8, 13, -21)[trial % 8]
        result = search(anchor - origin, primes, set(ranked[:count]), height + 1, budget)
        if result is not None:
            name, code = result
            dest = Path(name + '.lean')
            if not dest.exists():
                dest.write_text(code, encoding='utf-8')
            print(f'{name} at trial {trial + 1}, {count} free primes, origin {origin}', flush=True)
            return
    print(f'No extension found in {trials} bounded trials')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--trials', type=int, default=24)
    parser.add_argument('--conflicts', type=int, default=3000)
    parser.add_argument('--walk', action='store_true')
    parser.add_argument('--shuffle', action='store_true')
    args = parser.parse_args()
    if args.shuffle:
        shuffle_singletons(args.source, args.trials)
    else:
        (walk if args.walk else run)(args.source, args.trials, args.conflicts)
