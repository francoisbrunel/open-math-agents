"""Find or verify integer weights obstructing an arbitrary suffix of a seed."""

import argparse
import json
from collections import defaultdict
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def gap(weights, tail):
    cap = 0
    for p in tail:
        totals = defaultdict(int)
        for n, weight in weights.items():
            totals[n % p] += weight
        cap += max(totals.values(), default=0)
    return sum(weights.values()) - cap


def check_mixture(record, sites, tail):
    den = record["denominator"]
    assert type(den) is int and den > 0
    mass = defaultdict(int)
    for p, residue, num in record["classes"]:
        assert all(type(v) is int for v in (p, residue, num))
        assert p in tail and 0 <= residue < p and num > 0
        mass[p, residue] += num
    assert all(sum(value for (q, _), value in mass.items() if q == p) == den
               for p in tail)
    minimum = min(sum(mass.get((p, n % p), 0) for p in tail) for n in sites)
    assert minimum >= den
    print(f"prefix={record['early']}, {len(sites)} sites, "
          f"{len(mass)} positive masses, minimum coverage={minimum}/{den}")


def search(sites, tail):
    import highspy

    lp = highspy.Highs()
    lp.setOptionValue("output_flag", False)
    lp.setOptionValue("threads", 1)
    w = {n: lp.addVariable(lb=0, ub=1) for n in sites}
    caps = []
    for p in tail:
        cap = lp.addVariable(lb=0)
        caps.append(cap)
        rows = defaultdict(list)
        for n in sites:
            rows[n % p].append(w[n])
        for row in rows.values():
            lp.addConstr(sum(row) <= cap)
    lp.maximize(sum(w.values()) - sum(caps))
    if lp.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        raise RuntimeError(lp.modelStatusToString(lp.getModelStatus()))
    if lp.getObjectiveValue() < 1e-7:
        return None
    vals = {n: lp.val(v) for n, v in w.items()}
    for scale in [*range(1, 41), 100, 1000, 10000, 1000000]:
        weights = {n: round(scale*v) for n, v in vals.items() if round(scale*v)>0}
        if gap(weights, tail) > 0:
            return weights
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--early", type=int, default=133)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    primes = first_primes(200)
    seed = json.loads(Path("Couverture1223_5261.json").read_text())["200"]["residues"]
    record = json.loads(args.check.read_text()) if args.check else None
    early = record["early"] if record is not None else args.early
    assert type(early) is int and 0 <= early <= len(primes)
    sites = uncovered(1, 5263, primes[:early], seed[:early])
    tail = primes[early:]
    if record is not None and "classes" in record:
        check_mixture(record, sites, tail)
        raise SystemExit(0)
    weights = dict(record["weights"]) if record is not None else search(sites, tail)
    if weights is None:
        print(f"prefix={early}, no verified positive weighted deficit")
    else:
        assert all(type(n) is int and n in sites and type(w) is int and w>0
                   for n,w in weights.items())
        deficit = gap(weights, tail)
        assert deficit > 0
        print(f"prefix={early}, support={len(weights)}, max weight={max(weights.values())}, "
              f"total weight={sum(weights.values())}, deficit={deficit}")
        if args.save:
            with args.save.open("x") as f:
                json.dump({"early":early, "weights":sorted(weights.items())}, f)
