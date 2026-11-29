"""Remove implied constraints with up to two exceptions to the binary residues."""
from collections import Counter
from functools import reduce
from math import gcd
from pathlib import Path
import argparse
import json

from extensions_semences_687 import first_primes


def palette_mask(site, primes, rows):
    mask = 0
    for i, (p, a) in enumerate(zip(primes, rows)):
        r = site % p
        if r == a:
            mask |= 1 << (2*i)
        elif r == (a+1) % p:
            mask |= 1 << (2*i+1)
    return mask


def two_rows_may_miss(n, needed, primes, rows):
    """Cover needed with at most two exceptional rows, both avoiding n."""
    if not needed:
        return True
    root = needed[0]
    eligible = [(p,a,(a+1)%p,n%p) for p,a in zip(primes,rows)]
    for p, a, shifted, forbidden in eligible:
        choice = root % p
        if choice in (a, shifted, forbidden):
            continue
        remaining = [m for m in needed if m % p != choice]
        if not remaining:
            return True
        anchor = remaining[0]
        divisor = reduce(gcd,(abs(m-anchor) for m in remaining[1:]),0)
        for q, b, other, excluded in eligible:
            if q != p and divisor % q == 0 and anchor % q not in (b,other,excluded):
                return True
    return False


def compress(sites,primes,rows):
    masks = {n:palette_mask(n,primes,rows) for n in sites}
    retained = []
    removed = []
    for n in sorted(sites,key=lambda v:(masks[v].bit_count(),v)):
        needed = [m for m in retained if not masks[m] & ~masks[n]]
        if two_rows_may_miss(n,needed,primes,rows):
            retained.append(n)
        else:
            removed.append((n,len(needed)))
    return retained,removed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-sites", action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    rec = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    model = json.loads(Path("PositionsDeuxDerogations5262.json").read_text())
    height = rec["Y"] + 1
    assert model["height"] == height and model["exceptions"] == 2
    source = list(range(1,height+1)) if args.all_sites else model["sites"]
    retained,removed = compress(source,first_primes(200),rec["residues"])
    print(f"input={len(source)}, retained={len(retained)}, removed={len(removed)}")
    if removed:
        print("Witness pool sizes:",sorted(Counter(size for _,size in removed).items()))
    if args.output:
        with args.output.open("x") as dest:
            json.dump({"height":height,"exceptions":2,"sites":sorted(retained)},dest)
