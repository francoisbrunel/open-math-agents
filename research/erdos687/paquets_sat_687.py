"""Exact prefix completion by SAT on disjoint packets and small capacity deficits."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from random import Random
from pysat.card import CardEnc
from pysat.solvers import Solver

from extensions_semences_687 import first_primes, uncovered


def pack(primes, seed, early, lo, hi, solver_name, budget, extra):
    S = uncovered(lo,hi,primes[:early],seed[:early])
    tail = primes[early:]
    options = []
    by_prime = defaultdict(list)
    by_site = defaultdict(list)
    cells = {}
    for p in tail:
        residues = defaultdict(list)
        for n in S:
            residues[n % p].append(n)
        cells[p] = list(residues.values())
        for row in cells[p]:
            for size in range(2,len(row)+1):
                for group in combinations(row,size):
                    options.append((p,group))
                    var = len(options)
                    by_prime[p].append(var)
                    for n in group:
                        by_site[n].append(var)
    clauses = []
    last = len(options)

    def at_most(variables, cap):
        nonlocal last
        if cap < 0:
            clauses.append([])
        elif cap < len(variables):
            enc = CardEnc.atmost(variables,bound=cap,top_id=last)
            clauses.extend(enc.clauses)
            last = max(last,enc.nv)

    for group in [*by_prime.values(),*by_site.values()]:
        at_most(group,1)

    def capacity(p, stock):
        return max([1]+[sum(n in stock for n in row) for row in cells[p] if len(row)>1])

    def add_stock(stock):
        nonlocal last
        caps = {p:capacity(p,stock) for p in tail}
        slack = sum(caps.values())-len(stock)
        losses = []
        for p,cap in caps.items():
            scores = [(v,sum(n in stock for n in options[v-1][1])) for v in by_prime[p]]
            for needed in range(1,cap+1):
                if needed==1 and all(score for _,score in scores):
                    continue
                last += 1
                losses.append(last)
                if needed==1:
                    clauses.extend([-v,last] for v,score in scores if not score)
                else:
                    clauses.append([last]+[v for v,score in scores if score>=needed])
        at_most(losses,slack)
        return slack

    entire = set(S)
    slack = add_stock(entire)
    not_selected = []
    for n in S:
        last += 1
        not_selected.append(last)
        clauses.append([last]+by_site[n])
    at_most(not_selected,slack+sum(capacity(p,entire)==1 for p in tail))
    # Reuse the tight support of the independently checked 5292 instance.
    cuts = {frozenset(entire)}
    if extra:
        cuts.add(frozenset(entire-{118,430,1650,3078,3712,4986}))
    rng = Random(687)
    for _ in range(extra):
        order = S.copy()
        rng.shuffle(order)
        stock = set(S)
        current = slack
        for n in order:
            stock.remove(n)
            new = sum(capacity(p,stock) for p in tail)-len(stock)
            if new < current or (new == current and rng.randrange(4) != 0):
                current = new
            else:
                stock.add(n)
        cuts.add(frozenset(stock))
    others = [add_stock(stock) for stock in sorted(cuts,key=lambda g:(len(g),sorted(g)))
              if stock != entire]
    assigned = defaultdict(list)
    for n in S:
        for p,a in zip(tail,seed[early:]):
            if n % p==a:
                assigned[p].append(n)
                break
    warm = {(p,tuple(g)) for p,g in assigned.items() if len(g)>1}
    print(f"prefix={early}, sites={len(S)}, packets={len(options)}, full slack={slack}, "
          f"other slacks={others}, clauses={len(clauses)}",flush=True)
    with Solver(name=solver_name,bootstrap_with=clauses) as solver:
        solver.set_phases([i if item in warm else -i for i,item in enumerate(options,1)])
        solver.conf_budget(budget)
        status = solver.solve_limited()
        print(f"SAT status={status}, conflicts={solver.accum_stats()['conflicts']}",flush=True)
        if status is not True:
            return None
        positive = {v for v in solver.get_model() if v>0}
    used = {p:g[0]%p for i,(p,g) in enumerate(options,1) if i in positive}
    missed = [n for n in S if all(n%p!=a for p,a in used.items())]
    free = [p for p in tail if p not in used]
    assert len(missed)<=len(free)
    used.update((p,n%p) for p,n in zip(free,missed))
    rows = [used.get(p,a) for p,a in zip(primes,seed)]
    assert not uncovered(lo,hi,primes,rows)
    return rows


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--early",type=int,default=113)
    parser.add_argument("--lo",type=int,default=1)
    parser.add_argument("--height",type=int,default=5262)
    parser.add_argument("--budget",type=int,default=200000)
    parser.add_argument("--solver",default="cadical195")
    parser.add_argument("--extra",type=int,default=4)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    seed=json.loads(Path("Couverture1223_5261.json").read_text())["200"]["residues"]
    primes=first_primes(200)
    hi=args.lo+args.height
    rows=pack(primes,seed,args.early,args.lo,hi,args.solver,args.budget,args.extra)
    if rows is not None:
        left,right=args.lo-1,hi
        while any(left%p==a for p,a in zip(primes,rows)):
            left-=1
        while any(right%p==a for p,a in zip(primes,rows)):
            right+=1
        height=right-left-1
        rows=[(a-left)%p for p,a in zip(primes,rows)]
        assert not uncovered(1,height+1,primes,rows)
        with args.output.open("x") as dest:
            json.dump({"200":{"x":1223,"Y":height,"residues":rows}},dest)
        print(f"Directly verified length {height}.")
