"""Exclude or find every repair changing at most three rows from a one-hole orbit."""

from itertools import combinations
from math import gcd
import json
from pathlib import Path

from extensions_semences_687 import first_primes
from reconfiguration_un_trou_687 import component


def first_locks(states, start, height, ps):
    possible = [{s[i] for s in states} for i in range(len(ps))]
    owners = [[] for _ in range(height)]
    for p, choices in zip(ps,possible):
        for r in choices:
            for j in range((r-start)%p, height, p):
                owners[j].append(p)
    locked = []
    for p in ps:
        if p*p >= height:
            break
        points = [j+start for j,v in enumerate(owners) if v==[p]]
        assert points and len(possible[len(locked)])==1
        options = [q for q in ps if q!=p and q not in locked]
        for q in options:
            rest = [n for n in points if (n-points[0])%q]
            divisor = gcd(*(v-rest[0] for v in rest)) if rest else 0
            if any(divisor%r==0 for r in options if r!=q):
                raise ValueError(f"two rows may recapture permanent witnesses of {p}")
        locked.append(p)
    return locked


def inspect(start, height, primes, states, locked):
    k = len(locked)
    ps = primes[k:]
    sites = [n for n in range(start,start+height)
             if all(n%p!=r for p,r in zip(locked,states[0]))]
    tables = []
    for p in ps:
        bins = [0]*p
        for i,n in enumerate(sites):
            bins[n%p] |= 1 << i
        tables.append(bins)
    entire = (1 << len(sites))-1
    tested = 0
    for state in states:
        rows = [tab[r] for tab,r in zip(tables,state[k:])]
        any_hit = twice = 0
        for row in rows:
            twice |= row & any_hit
            any_hit |= row
        hole = entire ^ any_hit
        assert hole.bit_count()==1
        n = sites[hole.bit_length()-1]
        for i,old in enumerate(rows):
            lost = old & ~twice
            if lost.bit_count()>2:
                continue
            # Any target must hit n with some changed row. Once i is
            # selected there are at most two further changed rows.
            if not lost:
                return state, [(ps[i], n%ps[i])]
            new = tables[i][n%ps[i]]
            # A unique site of j can cease being private only if new covers it.
            # Removing old can create new private sites, so this filter is safe.
            pool = [j for j,m in enumerate(rows)
                    if i!=j and (m & ~(twice | new)).bit_count()<=1]
            fixed = new
            possible = set(pool)
            for j,m in enumerate(rows):
                if j!=i and j not in possible:
                    fixed |= m
            for j,h in combinations(pool,2):
                other = fixed
                for a in pool:
                    if a!=j and a!=h:
                        other |= rows[a]
                exposed = entire & ~other
                tested += 1
                if not exposed:
                    return state, [(ps[i], n%ps[i])]
                first = sites[(exposed & -exposed).bit_length()-1]
                for a,b in ((j,h),(h,j)):
                    rem = exposed & ~tables[a][first%ps[a]]
                    if not rem:
                        return state, [(ps[i],n%ps[i]),(ps[a],first%ps[a])]
                    second = sites[(rem & -rem).bit_length()-1]
                    if not (rem & ~tables[b][second%ps[b]]):
                        return state, [(ps[i],n%ps[i]),(ps[a],first%ps[a]),(ps[b],second%ps[b])]
            # A one-row finish can still occur if the pool has fewer than two rows.
            if len(pool)==1:
                j = pool[0]
                exposed = entire & ~fixed
                if exposed:
                    first = sites[(exposed & -exposed).bit_length()-1]
                    if not exposed & ~tables[j][first%ps[j]]:
                        return state, [(ps[i],n%ps[i]),(ps[j],first%ps[j])]
    return tested


if __name__ == "__main__":
    ps = first_primes(200)
    seed = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    for start in (0,1):
        states = []
        component(start,5262,ps,seed["residues"],states.append)
        locked = first_locks(states,start,5262,ps)
        result = inspect(start,5262,ps,states,locked)
        print(start,len(states),"states;",len(locked),"locked rows;",result,flush=True)
