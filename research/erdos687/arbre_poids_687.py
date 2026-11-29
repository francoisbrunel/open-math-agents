"""Branch on fractional row choices, certify leaves by integer weight inequalities."""

import argparse
from collections import defaultdict
import json
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def instance(early):
    primes = first_primes(200)
    seed = json.loads(Path("Couverture1223_5261.json").read_text())["200"]["residues"]
    sites = uncovered(1, 5263, primes[:early], seed[:early])
    cells = {}
    for p in primes[early:]:
        cells[p] = defaultdict(list)
        for n in sites:
            cells[p][n % p].append(n)
    return sites, cells


def weight_gap(weights, cells, choices):
    return sum(weights.values()) - sum(
        max(sum(weights.get(n, 0) for n in cells[p][r]) for r in residues)
        for p, residues in choices.items())


def split(choices, p, residues):
    first = frozenset(residues)
    assert first and first < choices[p]
    return choices | {p:first}, choices | {p:choices[p]-first}


def inspect(sites, cells, choices):
    import highspy

    lp = highspy.Highs()
    lp.setOptionValue("output_flag", False)
    lp.setOptionValue("threads", 1)
    weights = {n: lp.addVariable(lb=0, ub=1) for n in sites}
    caps, constraints = [], {}
    for p, residues in choices.items():
        cap = lp.addVariable(lb=0)
        caps.append(cap)
        for r in sorted(residues):
            constraints[p,r] = lp.addConstr(sum(weights[n] for n in cells[p][r]) <= cap)
    lp.maximize(sum(weights.values()) - sum(caps))
    assert lp.getModelStatus() == highspy.HighsModelStatus.kOptimal
    if lp.getObjectiveValue() > 1e-7:
        values = {n:lp.val(w) for n,w in weights.items()}
        for den in [*range(1, 16), 100, 10000, 1000000]:
            witness = {n:round(v*den) for n,v in values.items() if round(v*den)>0}
            if weight_gap(witness, cells, choices) > 0:
                return {"weights":sorted(witness.items())}
        raise ArithmeticError("Unable to reconstruct an integer separating weight")
    # Constraint prices guide the branch, but the proof checker never uses them.
    prices = lp.getSolution().row_dual
    candidates = [(p,r,abs(prices[c.index])) for (p,r),c in constraints.items()
                  if 1e-6 < abs(prices[c.index]) < 1-1e-6]
    if not candidates:
        # Handle a zero dual optimum by computing an explicit feasible mixture.
        lp = highspy.Highs()
        lp.setOptionValue("output_flag", False)
        lp.setOptionValue("threads", 1)
        variables = {}
        coverage = defaultdict(list)
        for p, residues in choices.items():
            group = []
            for r in sorted(residues):
                v = lp.addVariable(lb=0)
                variables[p,r] = v
                group.append(v)
                for n in cells[p][r]:
                    coverage[n].append(v)
            lp.addConstr(sum(group)==1)
        for n in sites:
            lp.addConstr(sum(coverage[n])>=1)
        lp.run()
        assert lp.getModelStatus() == highspy.HighsModelStatus.kOptimal
        candidates = [(p,r,lp.val(v)) for (p,r),v in variables.items()
                      if 1e-6 < lp.val(v) < 1-1e-6]
        if not candidates:
            assignment = {p:r for (p,r),v in variables.items() if lp.val(v)>0.5}
            assert all(any(n%p==r for p,r in assignment.items()) for n in sites)
            return {"cover":sorted(assignment.items())}
    p,r,_ = max(candidates, key=lambda c: (len(cells[c[0]][c[1]]),
                                           min(c[2],1-c[2]), -c[0], -c[1]))
    return {"prime":p, "residues":[r]}


def certify(node, cells, choices, sites):
    if "weights" in node:
        w = dict(node["weights"])
        assert all(n in sites and type(v) is int and v>=0 for n,v in w.items())
        assert weight_gap(w,cells,choices)>0
        return 1, 0
    if "cover" in node:
        a = dict(node["cover"])
        assert set(a)==set(choices) and all(r in choices[p] for p,r in a.items())
        assert all(any(n%p==r for p,r in a.items()) for n in sites)
        return 0, 1
    if "children" not in node:
        return 0, 0
    assert len(node["children"]) == 2
    parts = split(choices,node["prime"],node["residues"])
    counts = [certify(child,cells,part,sites) for child,part in zip(node["children"],parts)]
    return sum(c[0] for c in counts), sum(c[1] for c in counts)


def open_leaves(node):
    if "children" in node:
        return sum(open_leaves(c) for c in node["children"])
    return int("weights" not in node and "cover" not in node)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--early", type=int, default=130)
    parser.add_argument("--nodes", type=int, default=0, help="additional LP calls")
    parser.add_argument("file",type=Path)
    args = parser.parse_args()
    doc = json.loads(args.file.read_text()) if args.file.exists() else {"early":args.early,"root":{}}
    sites,cells = instance(doc["early"])
    choices = {p:frozenset(groups) for p,groups in cells.items()}
    budget = args.nodes
    def visit(node, domain):
        global budget
        if not budget or "weights" in node or "cover" in node:
            return
        if not node:
            budget -= 1
            node.update(inspect(sites,cells,domain))
            if "prime" in node:
                node["children"] = [{},{}]
        if "children" in node:
            for child,part in zip(node["children"],split(domain,node["prime"],node["residues"])):
                visit(child,part)
    if args.nodes:
        visit(doc["root"],choices)
    leaves,covers = certify(doc["root"],cells,choices,set(sites))
    pending = open_leaves(doc["root"])
    if args.nodes:
        tmp = args.file.with_suffix(".tmp")
        tmp.write_text(json.dumps(doc,separators=(",",":")))
        tmp.replace(args.file)
    print(f"prefix={doc['early']}, weight leaves={leaves}, integral covers={covers}, open={pending}")
