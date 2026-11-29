"""Transfer a full interval witness to a smaller cutoff by sliding and refilling."""

import argparse
from pathlib import Path
from random import Random
import re

from extensions_semences_687 import first_primes
from reorientation_centre_687 import optimize
from rejouer_certificats_687 import generate


def contract(source,cutoff,target,count,prefixes,seconds):
    text = source.read_text(encoding="utf-8")
    base = int(re.search(r"def residue : (?:Nat|ℕ) := (0x[0-9a-f]+|[0-9]+)",text)[1],0)
    x,length = map(int,re.search(r"certificate : Window (\d+) (\d+)",text).groups())
    if not 3<=cutoff<=x or target<1 or count<1:
        raise ValueError("the cutoff must fit the source and the search sizes must be positive")
    primes = [p for p in first_primes(x) if 2<p<=cutoff]
    covered_parity = base%2
    untouched = 1-covered_parity
    rows = {p:(base-untouched)*pow(2,-1,p)%p for p in primes}
    begin,end = (2-untouched)//2,(length-untouched)//2
    assert 2*begin+untouched>=1 and 2*end+untouched<=length
    half = (target+1)//4
    left,right = sorted((begin+half,end-half))
    start,stop = left-half,right+half
    missing = [0]
    for n in range(start,stop+1):
        missing.append(missing[-1]+int(all(n%p!=r for p,r in rows.items())))
    ranked = sorted((missing[c+half+1-start]-missing[c-half-start],c)
                    for c in range(left,right+1))
    used = []
    for deficit,c in ranked:
        if any(abs(c-d)<10 for d in used):
            continue
        used.append(c)
        shifted = {p:(r-c)%p for p,r in rows.items()}
        for first in prefixes:
            if first>=cutoff:
                continue
            result = optimize(shifted,half,first,seconds,Random(c+first),False)
            if result is None:
                continue
            def hit(n):
                return any(n%p==r for p,r in result.items())
            lo,hi = -half,half
            while hit(lo-1):
                lo -= 1
            while hit(hi+1):
                hi += 1
            h = 2*(hi-lo+1)+1
            residues = [1]+[(2*r-2*lo+2)%p for p,r in result.items()]
            data = {str(1+len(primes)):{"x":primes[-1],"Y":h,"residues":residues}}
            name = f"Plein{primes[-1]}_{h}"
            return name,generate(data,[1+len(primes)],name,64),c,deficit
        if len(used)>=count:
            break
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("cutoff",type=int)
    parser.add_argument("target",type=int)
    parser.add_argument("--count",type=int,default=3)
    parser.add_argument("--prefix",nargs="+",type=int,default=[797,617,521])
    parser.add_argument("--seconds",type=float,default=5)
    args = parser.parse_args()
    result = contract(args.source,args.cutoff,args.target,args.count,args.prefix,args.seconds)
    if result:
        name,proof,center,deficit = result
        Path(name+".lean").write_text(proof,encoding="utf8")
        print(name,"from normalized center",center,"with initial deficit",deficit,flush=True)
