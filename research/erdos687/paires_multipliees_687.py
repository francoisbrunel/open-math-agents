"""Check distinct-prime pairs after arbitrary early choices and a forbidden late class."""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt

from ancres_locales_687 import factor
from extensions_semences_687 import first_primes, uncovered


def candidates(height, cutoff, early_primes, late_primes):
    prime_list = first_primes(height)
    is_prime = {p for p in prime_list if p <= height}
    edges = []
    for m in range(1, isqrt(height//cutoff)+1):
        support = set(factor(m))
        if not support.issubset(early_primes):
            continue
        for q in sorted(is_prime):
            if q <= cutoff or 3*m*q < height or 2*m*q > height:
                continue
            for p in late_primes:
                other = q+6*p
                if other in is_prime and m*other <= height:
                    edges.append((p, m*q, m*other))
    return edges


def check(height=5000, cutoff=31, w=5):
    primes = [p for p in first_primes(cutoff) if p <= cutoff]
    early = [p for p in primes if p <= w]
    colors = [p for p in primes if 2*p > cutoff]
    edges = candidates(height, cutoff, early, colors)
    sizes = []
    for choices in product(*(range(p) for p in early)):
        residues = [*choices, *([0]*(len(primes)-len(early)))]
        holes = set(uncovered(1,height+1,primes,residues))
        by_color = defaultdict(list)
        for p,u,v in edges:
            if u in holes and v in holes:
                by_color[p].append((u,v))
        available = {}
        for p, pairs in by_color.items():
            popularity = Counter(u%p for u,_ in pairs)
            forbidden = popularity.most_common(1)[0][0]
            available[p] = [pair for pair in pairs if pair[0]%p != forbidden]
        used = set()
        claimed = {}
        for p in sorted(available, key=lambda k: len(available[k])):
            for u,v in available[p]:
                if u not in used and v not in used:
                    assert u != v and u%p == v%p
                    claimed[p] = u%p
                    used.update((u,v))
                    break
        revised = [claimed.get(p,r) for p,r in zip(primes,residues)]
        assert used <= holes and len(used) == 2*len(claimed)
        assert used.isdisjoint(uncovered(1,height+1,primes,revised))
        sizes.append(len(claimed))
    return min(sizes), max(sizes), len(sizes)


def check_band():
    primes = first_primes(30)
    height,w,z = 1330,31,53
    old = [p for p in primes if p <= z]
    sizes = []
    for mode in (lambda p: 1,lambda p: p-1,lambda p: (p+1)//2):
        assignment = [mode(p) if p<=w else 0 for p in old]
        before = set(uncovered(1,height+1,old,assignment))
        for end in (71,89,101):
            band = [p for p in primes if z<p<=end]
            after = set(uncovered(1,height+1,old+band,assignment+[0]*len(band)))
            records = [(m*q,m,q) for q in band for m in range(1,height//q+1)
                       if m*q in before]
            removed = {n for n,_,_ in records}
            assert removed == before-after and len(records) == len(removed)
            for n in before:
                for q in factor(n):
                    if q > z and (n//q)*end > height:
                        assert n in removed
            sizes.append(len(removed))
    return min(sizes),max(sizes)


if __name__ == "__main__":
    low, high, profiles = check()
    print(f"{profiles} early profiles: {low}..{high} compatible pairs after forbidding"
          " the most frequent candidate class of each late prime.")
    low,high = check_band()
    print(f"Nine added prime bands: {low}..{high} newly covered points;"
          " the factor decomposition counts each once.")
