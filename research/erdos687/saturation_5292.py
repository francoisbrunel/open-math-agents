"""Rebuild the SAT obstruction for the fixed 113-prime prefix at H=5292."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def saturated_clauses(seed):
    primes = first_primes(200)
    early = primes[:113]
    assert early[-1] == 617
    survivors = uncovered(1, 5293, early, seed[:113])
    omissions = {118, 430, 1650, 3078, 3712, 4986}
    tight = set(survivors) - omissions
    assert (len(survivors), len(tight)) == (181, 175)

    clauses = []
    variables = 0
    capacity = 0
    hits = {n: [] for n in survivors}

    def exactly_one(choices):
        clauses.append(choices)
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))

    for p in primes[113:]:
        groups = {}
        for n in survivors:
            groups.setdefault(n % p, []).append(n)
        sizes = {r: len(tight.intersection(row)) for r, row in groups.items()}
        maximum = max(sizes.values())
        assert maximum > 0
        capacity += maximum
        choices = []
        for r, row in groups.items():
            if sizes[r] == maximum:
                variables += 1
                choices.append(variables)
                for n in row:
                    hits[n].append(variables)
        exactly_one(choices)

    # Equality forces every prime to attain its maximum and each tight
    # point to be hit exactly once. The other six still need a hit.
    assert capacity == len(tight)
    for n, choices in hits.items():
        if n in tight:
            exactly_one(choices)
        else:
            clauses.append(choices)
    assert (variables, len(clauses)) == (693, 8667)
    return variables, clauses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=Path("Couverture1223_5247.json"))
    parser.add_argument("--dimacs", type=Path)
    parser.add_argument("--solver", help="optional python-sat solver name")
    args = parser.parse_args()
    seed = json.loads(args.seed.read_text(encoding="utf-8"))["200"]["residues"]
    variables, clauses = saturated_clauses(seed)
    print(f"{variables} variables, {len(clauses)} clauses", flush=True)
    if args.dimacs:
        with args.dimacs.open("w", encoding="ascii") as out:
            out.write(f"p cnf {variables} {len(clauses)}\n")
            for clause in clauses:
                out.write(" ".join(map(str, clause)) + " 0\n")
    if args.solver:
        from pysat.solvers import Solver

        with Solver(name=args.solver, bootstrap_with=clauses) as solver:
            print("SAT" if solver.solve() else "UNSAT", solver.accum_stats())
