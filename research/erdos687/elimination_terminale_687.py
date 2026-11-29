"""Exact terminal-row completion by eliminating prime choices from a finite sum."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import prod
from pathlib import Path
import re

from extensions_semences_687 import first_primes
from rejouer_certificats_687 import generate


@dataclass
class Factor:
    scope: tuple
    values: dict


def optimize(sites, labels, limit):
    counts = {p: Counter(n%p for n in sites) for p in labels}
    # A prime assigned no multi-site class remains available for any singleton.
    choices = {p: (None,)+tuple(r for r,c in counts[p].items() if c>1) for p in labels}
    factors = [Factor((p,), {(r,): -int(r is not None) for r in choices[p]}) for p in labels]
    for n in sites:
        scope = tuple(p for p in labels if counts[p][n%p]>1)
        if not scope:
            continue
        if prod(len(choices[p]) for p in scope)>limit:
            raise ValueError("initial factor exceeds table limit")
        factors.append(Factor(scope, {state:int(any(r==n%p for p,r in zip(scope,state)))
            for state in product(*(choices[p] for p in scope))}))

    pending = set(labels)
    decisions = []
    peak = 1
    while pending:
        def neighbors(p):
            return {q for f in factors if p in f.scope for q in f.scope}
        def volume(p):
            return prod(len(choices[q]) for q in neighbors(p))
        p = min(pending,key=lambda q:(volume(q),q))
        peak = max(peak,volume(p))
        if peak>limit:
            raise ValueError(f"elimination needs {peak} states at prime {p}")
        scope = tuple(sorted(neighbors(p)-{p}))
        batch = [f for f in factors if p in f.scope]
        factors = [f for f in factors if p not in f.scope]
        indices = [[(scope+(p,)).index(q) for q in f.scope] for f in batch]
        best, policy = {}, {}
        for state in product(*(choices[q] for q in scope)):
            for r in choices[p]:
                full = state+(r,)
                value = sum(f.values[tuple(full[i] for i in inds)] for f,inds in zip(batch,indices))
                if state not in best or value>best[state]:
                    best[state], policy[state] = value, r
        factors.append(Factor(scope,best))
        decisions.append((p,scope,policy))
        pending.remove(p)

    gain = sum(f.values[()] for f in factors)
    assignment = {}
    for p,scope,policy in reversed(decisions):
        assignment[p] = policy[tuple(assignment[q] for q in scope)]
    unused = [p for p in labels if assignment[p] is None]
    residual = [n for n in sites if not any(assignment[p]==n%p for p in labels)]
    for p,n in zip(unused,residual):
        assignment[p] = n%p
    assignment = {p:0 if r is None else r for p,r in assignment.items()}
    uncovered = [n for n in sites if all(n%p!=assignment[p] for p in labels)]
    assert len(uncovered)==max(0,len(sites)-len(labels)-gain)
    return assignment, uncovered, gain, peak


def read_witness(source):
    text = source.read_text(encoding="utf8")
    cutoff = int(re.search(r"certificate : Window (\d+)",text)[1])
    a = int(re.search(r"def residue : Nat := (0x[0-9a-f]+)",text)[1],16)
    return a,[p for p in first_primes(cutoff) if p<=cutoff]


def extended_certificate(a, primes, early, rows, height):
    full = {p:a%p for p in early} | rows
    def hit(n):
        return any(n%p==r for p,r in full.items())
    lo,hi = 1,height
    while hit(lo-1):
        lo -= 1
    while hit(hi+1):
        hi += 1
    h = hi-lo+1
    name = f"Plein{primes[-1]}_{h}"
    data = {str(len(primes)):dict(x=primes[-1],Y=h,residues=[(full[p]-lo+1)%p for p in primes])}
    proof = generate(data,[len(primes)],name,64).replace("import TemoinIntervalle687","import BorneExtremites687")
    proof = proof.replace("private def residue : Nat", "def residue : Nat")
    target = f"theorem certificate : Window {primes[-1]} {h} := window_of_slice "
    proof = proof.replace(target,f"theorem full_slice : Slice {primes[-1]} residue 1 {h+1} := ")
    proof = proof.replace(f"end At{len(primes)}",target+"full_slice\n"+f"end At{len(primes)}")
    return name,proof+f"\ntheorem {name}.bound : {h} ≤ Erdos687.Y {primes[-1]} :=\n  BorneExtremites687.catalogue {name}.At{len(primes)}.certificate\n#print axioms {name}.bound\n"


if __name__=="__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("height",type=int)
    cli.add_argument("counts",type=int,nargs="+")
    cli.add_argument("--limit",type=int,default=1000000)
    cli.add_argument("--lean",action="store_true")
    args = cli.parse_args()
    a,primes = read_witness(args.source)
    for k in args.counts:
        if not 1<=k<=len(primes) or args.height<1:
            cli.error("invalid prime count or interval height")
        early,late = primes[:-k],primes[-k:]
        sites = [n for n in range(1,args.height+1) if all((n-a)%p for p in early)]
        rows,missing,gain,peak = optimize(sites,late,args.limit)
        print("last",k,"first free",late[0],"stock",len(sites),"gain",gain,
              "uncovered",len(missing),"largest table",peak,flush=True)
        if args.lean and not missing:
            name,proof = extended_certificate(a,primes,early,rows,args.height)
            dest = Path(name+".lean")
            if not dest.exists():
                dest.write_text(proof,encoding="utf8")
            print(name,flush=True)
