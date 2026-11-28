"""Condition saturated rows at height 5292 and check separating weights exactly."""

import argparse
import json
from collections import Counter
from math import gcd
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def instance():
    primes = first_primes(200)
    seed = json.loads(Path("Couverture1223_5247.json").read_text())["200"]["residues"]
    points = sorted(uncovered(1, 5293, primes[:113], seed[:113]))
    loose = {118, 430, 1650, 3078, 3712, 4986}
    by_prime = {}
    rows = {}
    total = 0
    for p in primes[113:]:
        counts = Counter(n % p for n in points if n not in loose)
        cap = max(counts.values())
        total += cap
        by_prime[p] = [(p, a) for a, v in sorted(counts.items()) if v == cap]
        for key in by_prime[p]:
            rows[key] = frozenset(n for n in points if n % p == key[1])
    assert total == len(points) - len(loose) == 175
    return points, loose, by_prime, rows


def compatible(key, forced, rows, loose):
    if key[0] == forced[0]:
        return key == forced
    return not ((rows[key] & rows[forced]) - loose)


def check_cut(forced, weights, by_prime, rows, loose, live):
    assert all(weights.get(n, 0) >= 0 for n in loose)
    upper = 0
    for p, keys in by_prime.items():
        candidates = [key for key in keys if key in live and compatible(key, forced, rows, loose)]
        if not candidates:
            return True
        upper += max(sum(weights.get(n, 0) for n in rows[key]) for key in candidates)
    return upper < sum(weights.values())


def replay(cuts):
    points, loose, by_prime, rows = instance()
    live = set(rows)
    for p, a, entries in cuts:
        forced = (p, a)
        weights = dict(entries)
        assert forced in live and weights.keys() <= set(points)
        assert all(type(v) is int for v in weights.values()) and len(entries) == len(weights)
        assert check_cut(forced, weights, by_prime, rows, loose, live)
        live.remove(forced)
    return live


def lifted(forced, weights, support):
    points, loose, groups, rows = instance()
    assert set(weights) <= set(points) and all(type(w) is int for w in weights.values())
    assert all(weights.get(n, 0) >= 0 for n in loose) and forced in support
    gap = sum(weights.values())
    penalties = {}
    for keys in groups.values():
        candidates = [key for key in keys if compatible(key, forced, rows, loose)]
        scores = {key: sum(weights.get(n, 0) for n in rows[key]) for key in candidates}
        cap = max(score for key, score in scores.items() if key in support)
        gap -= cap
        penalties.update({key: score-cap for key, score in scores.items() if score > cap})
    assert gap > 0 and not penalties.keys() & support
    return gap, penalties


def sparse_cut(forced, support):
    import highspy
    points, loose, groups, rows = instance()
    lp = highspy.Highs()
    lp.setOptionValue("output_flag", False)
    lp.setOptionValue("threads", 1)
    plus = {n: lp.addVariable(obj=1) for n in points}
    minus = {n: lp.addVariable(obj=1) for n in points if n not in loose}
    cap = {p: lp.addVariable(lb=-highspy.kHighsInf) for p in groups}
    def score(ns):
        return lp.qsum(plus[n] for n in ns) - lp.qsum(minus[n] for n in ns if n in minus)
    for key in sorted(support):
        if compatible(key, forced, rows, loose):
            lp.addConstr(score(rows[key]) <= cap[key[0]])
    lp.addConstr(score(points) >= 1 + lp.qsum(cap.values()))
    lp.run()
    if lp.getModelStatus() == highspy.HighsModelStatus.kInfeasible:
        return None
    assert lp.getModelStatus() == highspy.HighsModelStatus.kOptimal
    values = {n: lp.val(plus[n]) - (lp.val(minus[n]) if n in minus else 0) for n in points}
    for scale in (1, 2, 3, 4, 6, 12, 60, 1000, 10**6):
        weights = {n: round(scale*v) for n, v in values.items() if round(scale*v)}
        if check_cut(forced, weights, groups, rows, loose, support):
            return weights
    raise ArithmeticError(("failed to round", forced))


def search():
    import highspy

    points, loose, by_prime, rows = instance()
    solver = highspy.Highs()
    solver.setOptionValue("output_flag", False)
    solver.setOptionValue("presolve", "off")
    solver.setOptionValue("threads", 1)
    variables = {key: solver.addVariable(lb=0, ub=1) for key in rows}
    for n in points:
        hits = solver.qsum(variables[key] for key in rows if n in rows[key])
        solver.addConstr(hits >= 1 if n in loose else hits == 1)
    for keys in by_prime.values():
        solver.addConstr(solver.qsum(variables[key] for key in keys) == 1)
    live = set(rows)
    cuts = []
    while True:
        before = len(live)
        for forced in sorted(live):
            forbidden = [key for key in live if not compatible(key, forced, rows, loose)]
            for key in forbidden:
                solver.changeColBounds(variables[key].index, 0, 0)
            solver.run()
            status = solver.getModelStatus()
            if status == highspy.HighsModelStatus.kInfeasible:
                _, exists, ray = solver.getDualRay()
                assert exists
                for scale in (1, 10, 100, 10**4, 10**7, 10**10):
                    weights = {n: round(float(v) * scale) for n, v in zip(points, ray)}
                    if check_cut(forced, weights, by_prime, rows, loose, live):
                        break
                else:
                    raise ArithmeticError(("failed to certify", forced))
                content = gcd(*weights.values()) or 1
                cuts.append([*forced, [[n, w // content] for n, w in weights.items() if w]])
                live.remove(forced)
                solver.changeColBounds(variables[forced].index, 0, 0)
            else:
                assert status == highspy.HighsModelStatus.kOptimal
            for key in forbidden:
                solver.changeColBounds(variables[key].index, 0, 1)
        print(f"Remaining rows {before} -> {len(live)}", flush=True)
        if before == len(live) or any(not live.intersection(group) for group in by_prime.values()):
            return cuts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--find-lift", action="store_true")
    parser.add_argument("--cuts", type=Path, default=Path("Conditionnement5292.json"))
    args = parser.parse_args()
    if args.search:
        cuts = search()
        replay(cuts)
        args.cuts.write_text(json.dumps(cuts, separators=(",", ":")) + "\n", encoding="ascii")
    cuts = json.loads(args.cuts.read_text(encoding="ascii"))
    live = replay(cuts)
    print(f"{len(cuts)} exact row exclusions; {len(live)} rows remain.")
    witness = json.loads(Path("FractionnaireCycles5292.json").read_text())
    mass = {(p, r): w for p, r, w in witness["classes"]}
    support = set(mass)
    first = json.loads(Path("CouvertureFractionnaire5292.json").read_text())
    assert support <= live and all((p, r) in live for p, r, _ in first["classes"])
    lift_path = Path("CoupeRelevee5292.json")
    if args.find_lift:
        best = None
        for key in sorted(support):
            if mass[key] == witness["denominator"]:
                continue
            weights = sparse_cut(key, support)
            if weights is None:
                continue
            gap, penalty = lifted(key, weights, support)
            rank = (len(weights) + len(penalty), len(weights), sum(map(abs, weights.values())))
            if best is None or rank < best:
                best = rank
                lift_path.write_text(json.dumps([*key, sorted(weights.items())]) + "\n", encoding="ascii")
    p, r, entries = json.loads(lift_path.read_text(encoding="ascii"))
    gap, penalty = lifted((p, r), dict(entries), support)
    lhs = gap * mass[p, r]
    rhs = sum(a * mass.get(k, 0) for k, a in penalty.items())
    assert lhs > rhs
    print(f"Lift at {(p,r)}: {len(entries)} signed weights, gap {gap}, {len(penalty)} penalties; "
          f"witness violates by {lhs-rhs}/{witness['denominator']}.")
