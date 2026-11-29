"""Exact rational cores for simultaneous choices of a few residue classes."""
import json
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
from collections import Counter
from functools import lru_cache

from extensions_semences_687 import first_primes
from tranches_de_premiers_687 import prime_flags


def basis_sites(sites, primes):
    pivots = {}
    selected = []
    for n in sites:
        vector = [1]
        for p in primes:
            vector += [value * (n % p) for value in vector]
        for j, entry in enumerate(vector):
            if not entry:
                continue
            if j not in pivots:
                pivots[j] = [Fraction(value, entry) for value in vector[j:]]
                selected.append(n)
                break
            for i, coeff in enumerate(pivots[j], j):
                vector[i] -= entry * coeff
        if len(selected) == 2**len(primes):
            break
    return selected


def robust_core(sites, primes, exemptions):
    pool = list(sites)
    core = []
    for _ in range(exemptions+1):
        layer = basis_sites(pool, primes)
        if not layer:
            break
        core.extend(layer)
        removed = set(layer)
        pool = [n for n in pool if n not in removed]
    return core


def miss_mask(sites, primes, residues):
    return {n for n in sites if all(n % p != a for p, a in zip(primes, residues))}


def test_interval(height, free):
    rec = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    fixed = [(p,a) for p,a in zip(first_primes(200), rec["residues"]) if p not in free]
    sites = [n for n in range(1,height+1) if all(n % p != a for p,a in fixed)]
    assignments = list(product(*(range(p) for p in free)))
    misses = [miss_mask(sites,free,a) for a in assignments]
    minimum = min(map(len,misses))
    budget = max(0,minimum-1)
    core = robust_core(sites,free,budget)
    sample = set(core)
    for missing in misses:
        if len(missing & sample) <= budget:
            assert missing <= sample
    assert min(len(missing & sample) for missing in misses) >= min(minimum,budget+1)
    print(f"H={height}, free={free}, sites={len(sites)}, exemptions={budget}, "
          f"core={len(core)}, minimum misses={minimum}, assignments={len(assignments)}")


def test_sharpness():
    primes = (2,3,5)
    period = prod(primes)
    sites = [n for n in range(3*period) if all(n % p in (0,1) for p in primes)]
    core = robust_core(sites,primes,2)
    assert len(core) == len(sites) == 24
    for n in sites:
        opposite = [1-(n % p) for p in primes]
        misses = miss_mask(sites,primes,opposite)
        assert n in misses and len(misses-{n}) == 2
    print("Sharpness: each of the 24 sites is necessary with 3 free primes and 2 exemptions.")


def pooled_core(sites, primes, k, exemptions):
    if not sites:
        return []
    assert all(p*p > max(sites)-min(sites) for p in primes)
    line_limit = 1 + exemptions + k
    total_limit = 1 + exemptions + k*line_limit
    counts = Counter()
    selected = []
    for n in sites:
        labels = [(p,n % p) for p in primes]
        if any(counts[label] >= line_limit for label in labels):
            continue
        selected.append(n)
        counts.update(labels)
        if len(selected) == total_limit:
            break
    return selected


def maximum_hits(sites, primes, k):
    masks = set()
    for p in primes:
        rows = {}
        for i,n in enumerate(sites):
            rows[n % p] = rows.get(n % p,0) | (1 << i)
        masks.update(rows.values())
    # Allow even several different rows for the same modulus.
    @lru_cache(None)
    def count(holes, left):
        if left == 0 or not holes:
            return 0
        return max((holes & row).bit_count() + count(holes & ~row,left-1)
                   for row in masks if holes & row)
    return count((1 << len(sites))-1,k)


def test_pool():
    rec = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    primes = first_primes(200)
    fixed = [(p,a) for p,a in zip(primes,rec["residues"]) if p*p < 5262]
    sites = [n for n in range(1,5263) if all(n % p != a for p,a in fixed)]
    free = [p for p in primes if p*p >= 5262]
    core = pooled_core(sites,free,3,2)
    misses = len(core)-maximum_hits(core,free,3)
    assert misses > 2
    print(f"H=5262, candidate primes={len(free)}, sites={len(sites)}, "
          f"test sites={len(core)}, minimum misses on test with any 3 rows={misses}")
    vertices = [101,103,107,109,113]
    edges = list(combinations(vertices,2))
    sites = [a*b for a,b in edges]
    span = max(sites)-min(sites)
    # Every larger prime contributes singleton residues once p exceeds the span.
    free = [p for p in range(isqrt(span)+1,span+2)
            if all(p % d for d in range(2,isqrt(p)+1))]
    core = pooled_core(sites,free,3,0)
    assert len(core) == len(sites) == 10 and maximum_hits(sites,free,3) == 9
    for edge,site in zip(edges,sites):
        kept = set(vertices)-set(edge)
        assert {n for n in sites if all(n % p for p in kept)} == {site}
    print(f"Five prime vertices, span={span}, all 10 sites necessary for the 3-row test.")


def test_determinant():
    x, width = 500_000, 30
    flags = prime_flags(2*x)
    for q in range(x+1,2*x-width):
        if not flags[q] or sum(flags[q:q+width+1]) < 6:
            continue
        shifts = [i for i in range(width+1) if flags[q+i]]
        for chosen in combinations(shifts,6):
            edges = list(combinations(chosen,2))
            def determinant(triple):
                (a,b),(c,d),(e,f) = triple
                u,v,w = a+b,c+d,e+f
                return u*(c*d-e*f) + v*(e*f-a*b) + w*(a*b-c*d)
            eligible = [triple for triple in combinations(edges,3)
                        if len(set().union(*triple)) == 6]
            if all(determinant(triple) for triple in eligible):
                break
        else:
            continue
        break
    else:
        raise ValueError("No suitable prime cluster in the tested interval")
    products = [(q+a)*(q+b) for a,b in edges]
    cutoff = 6*width**3
    double = []
    for p in range(cutoff+1,x+1):
        if not flags[p]:
            continue
        rows = {}
        for i,n in enumerate(products):
            rows.setdefault(n % p,[]).append(i)
        assert all(len(row) <= 2 for row in rows.values())
        pairs = [tuple(row) for row in rows.values() if len(row) == 2]
        for i,j in pairs:
            rational_line = {h for h in range(len(edges))
                             if determinant((edges[i],edges[j],edges[h])) == 0}
            assert rational_line == {i,j}
        if pairs:
            double.append(pairs)
    @lru_cache(None)
    def pack(j, used):
        if j == len(double):
            return 0
        best = pack(j+1,used)
        for i,h in double[j]:
            mask = (1 << i) | (1 << h)
            if not mask & used:
                best = max(best,1+pack(j+1,used | mask))
        return best
    pairs = pack(0,0)
    print(f"prime cluster={[q+i for i in chosen]}, sites={len(products)}, "
          f"{cutoff}<p<={x}, primes with any double hit={len(double)}, "
          f"minimum distinct rows={len(products)-pairs}")


if __name__ == "__main__":
    for height in (5262,5400):
        test_interval(height,(2,3,5))
        test_interval(height,(7,13,19))
    test_sharpness()
    test_pool()
    test_determinant()
