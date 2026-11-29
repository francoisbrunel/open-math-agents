"""Find independently replayable obstructions at a fixed early CRT prefix."""
from argparse import ArgumentParser
from bisect import bisect_right
from pathlib import Path
import re

from extensions_semences_687 import first_primes


def longest(points):
    # Within one column take heights from high to low, so equal columns
    # and equal heights can both participate in the antichain.
    points.sort(key=lambda pt: (pt[0], -pt[1]))
    tails, endpoints, parent = [], [], []
    for index, (_, v, _) in enumerate(points):
        at = bisect_right(tails, -v)
        parent.append(endpoints[at-1] if at else -1)
        if at == len(tails):
            tails.append(-v)
            endpoints.append(index)
        else:
            tails[at], endpoints[at] = -v, index
    result = []
    j = endpoints[-1] if endpoints else -1
    while j >= 0:
        result.append(points[j][2])
        j = parent[j]
    return result[::-1]


def examine(a, height, primes, count):
    if not 1 <= count <= len(primes):
        raise ValueError("invalid terminal prime count")
    early, late = primes[:-count], primes[-count:]
    X, D = late[0]-1, late[-1]-late[0]+1
    sites = [n for n in range(1, height+1) if all((n-a)%p for p in early)]
    best = []
    for t in range(X):
        points = []
        for n in sites:
            u, v = divmod(n+t, X)
            if u*D <= v:
                points.append((u,v,n))
        staircase = longest(points)
        if len(staircase) > len(best):
            best = staircase
    # This verification is independent of the geometric search and
    # directly certifies that no row can hit two of the witness sites.
    assert all(len({n%p for n in best}) == len(best) for p in late)
    return len(sites), best


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("height",type=int)
    cli.add_argument("counts",type=int,nargs="+")
    args = cli.parse_args()
    text = args.source.read_text(encoding="utf8")
    cutoff = int(re.search(r"certificate : Window (\d+)",text)[1])
    a = int(re.search(r"def residue : Nat := (0x[0-9a-f]+)",text)[1],16)
    primes = [p for p in first_primes(cutoff) if p<=cutoff]
    for k in args.counts:
        size, witness = examine(a,args.height,primes,k)
        print("terminal labels",k,"survivors",size,"staircase",len(witness),
              "forced uncovered",max(0,len(witness)-k),"sites",witness,flush=True)
