"""Search prime-by-prime mixtures of archived covering certificates."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from pysat.solvers import Solver

from extensions_semences_687 import first_primes, uncovered


def one_step_core(primes, rows, height):
    """Return either a hybrid cover or an inclusion-minimal set of blocking sites."""
    clauses = [[] for _ in range(height + 1)]
    for i, (p, r) in enumerate(zip(primes, rows), 1):
        for shift, literal in ((0, -i), (1, i)):
            for j in range((r + shift - 1) % p, height + 1, p):
                clauses[j].append(literal)
    width = len(primes)
    selectors = [width + n for n in range(1, height + 2)]
    guarded = [row + [-key] for row, key in zip(clauses, selectors)]
    with Solver(name="cadical195", bootstrap_with=guarded) as solver:
        if solver.solve(assumptions=selectors):
            model = set(solver.get_model())
            result = [(r + (i in model)) % p for i, (p, r) in enumerate(zip(primes, rows), 1)]
            assert not uncovered(1, height + 2, primes, result)
            return result, None
        core = sorted(solver.get_core())
        for key in core.copy():
            if key in core:
                trial = [s for s in core if s != key]
                if not solver.solve(assumptions=trial):
                    core = sorted(solver.get_core())
        assert not solver.solve(assumptions=core)
        sites = [key - width for key in core]
        return None, [(n, clauses[n - 1]) for n in sites]


def one_free_prime(primes, rows, height, core):
    """Test all choices of one arbitrary prime class and binary choices elsewhere."""
    sites = [n for n, _ in core]
    clauses = [[] for _ in range(height + 1)]
    for i, (p, r) in enumerate(zip(primes, rows), 1):
        for shift, lit in ((0, -i), (1, i)):
            for j in range((r + shift - 1) % p, height + 1, p):
                clauses[j].append(lit)
    cases = 0
    for free, p in enumerate(primes, 1):
        keys = {r: i for i, r in enumerate(sorted({n % p for n in sites}), len(primes) + 1)}
        guarded = []
        for n, clause in enumerate(clauses, 1):
            fixed = [lit for lit in clause if abs(lit) != free]
            if n % p in keys:
                fixed.append(-keys[n % p])
            guarded.append(fixed)
        with Solver(name="cadical195", bootstrap_with=guarded) as solver:
            for r, key in keys.items():
                cases += 1
                if solver.solve(assumptions=[v for v in keys.values() if v != key]):
                    model = set(solver.get_model())
                    new = [(a + (i in model)) % q for i, (q, a) in enumerate(zip(primes, rows), 1)]
                    new[free - 1] = r
                    assert not uncovered(1, height + 2, primes, new)
                    return new, cases
    return None, cases


def solve(primes, choices, height, budget):
    hit = [[] for _ in range(height)]
    clauses = []
    literals = []
    for p, options in zip(primes, choices):
        block = []
        for r in sorted(options):
            literals.append((p, r))
            literal = len(literals)
            block.append(literal)
            for i in range((r - 1) % p, height, p):
                hit[i].append(literal)
        if len(block) == 1:
            clauses.append(block)
        else:
            clauses.extend([-i, -j] for i, j in combinations(block, 2))
    with Solver(name="cadical195", bootstrap_with=clauses + hit) as solver:
        solver.conf_budget(budget)
        status = solver.solve_limited()
        if status is not True:
            return status, None
        selected = {p: r for lit in solver.get_model() if 0 < lit <= len(literals)
                    for p, r in [literals[lit - 1]]}
    rows = [selected.get(p, min(options)) for p, options in zip(primes, choices)]
    assert not uncovered(1, height + 1, primes, rows)
    return True, rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, default=5262)
    parser.add_argument("--budget", type=int, default=10000)
    parser.add_argument("--one-free", action="store_true",
                        help="test one unrestricted class alongside independent unit shifts")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    primes = first_primes(200)
    inputs = [json.loads(path.read_text())["200"] for path in
              sorted(Path(".").glob("Couverture1223_*.json"))]
    if args.one_free:
        seed = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
        rows, core = one_step_core(primes, seed["residues"], seed["Y"])
        if rows is None:
            print(f"binary core at sites {[n for n, _ in core]}")
            rows, cases = one_free_prime(primes, seed["residues"], seed["Y"], core)
            print(f"tested {cases} unrestricted residue choices; cover={rows is not None}")
        if rows is not None:
            with args.output.open("x") as out:
                json.dump({"200": {"x": 1223, "Y": seed["Y"] + 1, "residues": rows}}, out)
        raise SystemExit(0)
    for reflected in (False, True):
        for side in (0, 1):
            domains = [set() for _ in primes]
            for record in inputs:
                for p, r, domain in zip(primes, record["residues"], domains):
                    domain.add((r + side * (args.height - record["Y"])) % p)
                    if reflected:
                        domain.add((args.height + 1 - r - side * (args.height - record["Y"])) % p)
            status, rows = solve(primes, domains, args.height, args.budget)
            print(f"reflection={reflected} side={side}: {status}", flush=True)
            if rows is not None:
                lower, upper = 0, args.height + 1
                while any(lower % p == r for p, r in zip(primes, rows)):
                    lower -= 1
                while any(upper % p == r for p, r in zip(primes, rows)):
                    upper += 1
                rows = [(r - lower) % p for p, r in zip(primes, rows)]
                height = upper - lower - 1
                assert not uncovered(1, height + 1, primes, rows)
                with args.output.open("x") as out:
                    json.dump({"200": {"x": 1223, "Y": height, "residues": rows}}, out)
                print(f"Verified cover of length {height}.")
                break
        else:
            continue
        break
