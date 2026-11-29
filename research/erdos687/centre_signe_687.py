"""Compare the centered unit radius with unsigned and signed-pair relaxations."""

from itertools import product
from math import prod


def wheel(primes):
    period = prod(primes)
    unit = bytearray([1])*period
    for p in primes:
        unit[::p] = bytes(len(range(0,period,p)))
    first = unit.index(1)
    previous_unit = first
    previous_gap = 0
    first_gap = 0
    longest = centered = 0
    for n in range(first+1,period+first+1):
        if not unit[n%period]:
            continue
        gap = n-previous_unit
        if not first_gap:
            first_gap = gap
        centered = max(centered,min(previous_gap,gap))
        longest = max(longest,gap)
        previous_unit,previous_gap = n,gap
    centered = max(centered,min(previous_gap,first_gap))
    return longest-1,centered-1


def unsigned_bounds(primes):
    """Work on even sites divided by two; each odd row has a magnitude and sign."""
    best_double = best_parity = best_actual = 0
    all_signs = (1 << (1 << len(primes)))-1
    sign_masks = [sum(1 << j for j in range(1 << len(primes)) if (j >> i) & 1)
                  for i in range(len(primes))]
    for magnitudes in product(*(range(1,(p+1)//2) for p in primes)):
        parent = list(range(len(primes)))
        parity = [0]*len(primes)
        def root(i):
            v = 0
            while parent[i]!=i:
                v ^= parity[i]
                i = parent[i]
            return i,v
        consistent = True
        orientations = all_signs
        n = 0
        while True:
            n += 1
            hits = []
            for i,(p,r) in enumerate(zip(primes,magnitudes)):
                m = n%p
                if m==r or m==p-r:
                    hits.append((i,int(m!=r)))
            if len(hits)<2:
                break
            if orientations:
                pos = neg = 0
                for i,f in hits:
                    mask = sign_masks[i]
                    if f:
                        mask ^= all_signs
                    pos |= mask
                    neg |= mask ^ all_signs
                orientations &= pos & neg
                if orientations:
                    best_actual = max(best_actual,n)
            if consistent and len(hits)==2:
                (i,a),(j,b) = hits
                s,u = root(i)
                t,v = root(j)
                delta = 1^a^b^u^v
                if s==t:
                    consistent = not delta
                else:
                    parent[s],parity[s] = t,delta
            if consistent:
                best_parity = max(best_parity,n)
        best_double = max(best_double,n-1)
    return 2*best_double+1,2*best_parity+1,2*best_actual+1


if __name__ == "__main__":
    ps = (2,3,5,7,11,13,17,19,23)
    for count in range(2,len(ps)+1):
        old = ps[:count]
        pair = unsigned_bounds(old[1:])
        if old[-1]<=19:
            y,r = wheel(old)
            assert r==pair[2]<=pair[1]<=pair[0]
            print(old[-1],"Y,R",y,r,"unsigned,pair",*pair[:2],flush=True)
        else:
            print(old[-1],"unsigned,pair,exact",*pair,flush=True)
