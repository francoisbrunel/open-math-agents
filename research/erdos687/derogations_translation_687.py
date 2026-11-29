"""Exact search with a bounded number of exceptions to the binary translation."""

import argparse
import json
from pathlib import Path

from pysat.card import CardEnc
from pysat.solvers import Solver

from extensions_semences_687 import first_primes, uncovered
from melanges_certificats_687 import one_step_core


def check_sites(primes, rows, sites, exceptions, solver_name, budget):
    """Independently rebuild a direct, one-hot model on a saved set of sites."""
    clauses = []
    by_site = [[] for _ in sites]
    free = list(range(1, len(primes) + 1))
    last_id = max(free)
    for flag, p, r in zip(free, primes, rows):
        choices = {}
        for i, n in enumerate(sites):
            residue = n % p
            if residue not in choices:
                last_id += 1
                choices[residue] = last_id
                if residue not in (r, (r + 1) % p):
                    clauses.append([-last_id, flag])
            by_site[i].append(choices[residue])
        bound = CardEnc.atmost(list(choices.values()), bound=1, top_id=last_id)
        clauses.extend(bound.clauses)
        last_id = max(last_id, bound.nv)
    bound = CardEnc.atmost(free, bound=exceptions, top_id=last_id)
    clauses.extend(bound.clauses)
    with Solver(name=solver_name, bootstrap_with=clauses + by_site) as solver:
        solver.conf_budget(budget)
        return solver.solve_limited()


def search(primes, rows, height, exceptions, budget, solver_name="cadical195", core_out=None):
    length = len(primes)
    original = list(range(1, length + 1))
    shifted = list(range(length + 1, 2 * length + 1))
    free = list(range(2 * length + 1, 3 * length + 1))
    cap = CardEnc.atmost(free, bound=exceptions, top_id=3 * length)
    last_id = max(3 * length, cap.nv)
    exotic = [{} for _ in primes]
    prefix = [0] * length
    covered, core = one_step_core(primes, rows, height)
    if covered is not None:
        return True, covered, 0
    active = set()
    pending = [n for n, _ in core]
    rounds = 0
    with Solver(name=solver_name, bootstrap_with=cap.clauses) as solver:
        for a, b, c in zip(original, shifted, free):
            for clause in ([a,b,c], [-a,-b], [-a,-c], [-b,-c]):
                solver.add_clause(clause)
        while pending:
            for n in pending:
                clause = []
                for i, (p, r) in enumerate(zip(primes, rows)):
                    residue = n % p
                    if residue == r:
                        clause.append(original[i])
                    elif residue == (r + 1) % p:
                        clause.append(shifted[i])
                    else:
                        if residue not in exotic[i]:
                            lit, new_prefix = last_id + 1, last_id + 2
                            last_id = new_prefix
                            exotic[i][residue] = lit
                            solver.add_clause([-lit, free[i]])
                            solver.add_clause([-lit, new_prefix])
                            if prefix[i]:
                                solver.add_clause([-prefix[i], new_prefix])
                                solver.add_clause([-prefix[i], -lit])
                            prefix[i] = new_prefix
                        clause.append(exotic[i][residue])
                solver.add_clause(clause)
            active.update(pending)
            rounds += 1
            solver.set_phases(original)
            solver.conf_budget(budget)
            status = solver.solve_limited()
            if status is not True:
                if status is False and core_out is not None:
                    with core_out.open("x") as out:
                        json.dump({"height": height + 1, "exceptions": exceptions,
                                   "sites": sorted(active)}, out)
                return status, None, len(active)
            model = set(solver.get_model())
            result = list(rows)
            for i, (p, r) in enumerate(zip(primes, rows)):
                if shifted[i] in model:
                    result[i] = (r + 1) % p
                elif free[i] in model:
                    result[i] = next((s for s, v in exotic[i].items() if v in model), r)
            holes = uncovered(1, height + 2, primes, result)
            assert not active.intersection(holes)
            if not holes:
                assert sum(s not in (r, (r+1) % p) for s,r,p in zip(result,rows,primes)) <= exceptions
                return True, result, len(active)
            # A spread-out batch keeps the restricted formulas small.
            batch = min(48, len(holes))
            pending = [holes[j * len(holes) // batch] for j in range(batch)]
            if rounds % 10 == 0:
                print(f"round {rounds}, constrained sites {len(active)}, missed {len(holes)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exceptions", type=int, default=2)
    parser.add_argument("--budget", type=int, default=50000)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--core-out", type=Path)
    parser.add_argument("--check-core", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    primes = first_primes(200)
    if args.check_core:
        core = json.loads(args.check_core.read_text())
        assert core["height"] == data["Y"] + 1 and core["exceptions"] == args.exceptions
        assert len(set(core["sites"])) == len(core["sites"])
        assert all(1 <= n <= core["height"] for n in core["sites"])
        result = check_sites(primes, data["residues"], core["sites"], args.exceptions,
                             args.solver, args.budget)
        print(f"Independent one-hot model on {len(core['sites'])} sites: {result}")
        raise SystemExit(0)
    status, rows, sites = search(primes, data["residues"], data["Y"], args.exceptions,
                                 args.budget, args.solver, args.core_out)
    print(f"exceptions={args.exceptions}, constrained sites={sites}, status={status}", flush=True)
    if rows is not None:
        with args.output.open("x") as out:
            json.dump({"200": {"x": 1223, "Y": data["Y"] + 1, "residues": rows}}, out)
