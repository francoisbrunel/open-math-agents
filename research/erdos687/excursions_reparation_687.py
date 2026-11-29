"""Repair a fixed target with small temporary sets of uncovered sites."""

import argparse
import json
import random
from collections import Counter
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered
from prolonger_orbite_687 import complete


def trial(data, height, limit, seed, frozen, sat_budget=0):
    rng = random.Random(seed)
    primes = first_primes(len(data["residues"]))
    initial = list(data["residues"])
    points = uncovered(1, height+1, primes[:frozen], initial[:frozen])
    ps = primes[frozen:]
    tables = []
    for p in ps:
        table = [0]*p
        for i,n in enumerate(points):
            table[n%p] |= 1 << i
        tables.append(table)
    entire = (1 << len(points))-1
    rows = initial[frozen:]
    best = rows[:]
    least = height
    counts_by_row = [Counter() for _ in ps]
    for step in range(limit):
        if step and step % 450 == 0:
            rows = (best if rng.random()<0.7 else initial[frozen:])[:]
        masks = [table[r] for table,r in zip(tables,rows)]
        hit = twice = 0
        for m in masks:
            twice |= hit & m
            hit |= m
        defect = (entire ^ hit).bit_count()
        if sat_budget and defect and defect<=2:
            for counts,r in zip(counts_by_row,rows):
                counts[r] += 3-defect
        if sat_budget and step and step%1000==0:
            from melanges_certificats_687 import solve
            palette = [{r} for r in initial[:frozen]]
            palette += [{r} | {v for v,_ in counts.most_common(18)}
                        for r,counts in zip(initial[frozen:], counts_by_row)]
            sat, model = solve(primes,palette,height,sat_budget)
            print("palette",step,"choices",sum(map(len,palette)),"SAT",sat,flush=True)
            if sat:
                rows = model[frozen:]
                defect = 0
        if not defect:
            result = initial[:frozen]+rows
            ends = uncovered(-128,height+129,primes,result)
            lo = max(n for n in ends if n<1)
            hi = min(n for n in ends if n>height)
            result = [(r-lo)%p for r,p in zip(result,primes)]
            assert not uncovered(1,hi-lo,primes,result)
            return dict(x=primes[-1],Y=hi-lo-1,residues=result,step=step,seed=seed)
        if defect<least or (defect==least and rng.random()<0.1):
            least,best = defect,rows[:]
        counts = [(m & ~twice).bit_count() for m in masks]
        light = [i for i,c in enumerate(counts) if c<=1]
        doubles = [i for i,c in enumerate(counts) if c==2]
        triples = [i for i,c in enumerate(counts) if c==3]
        rng.shuffle(doubles)
        extra = doubles[:rng.randint(2,5)]
        if triples and rng.random()<0.25:
            extra.append(rng.choice(triples))
        # Try a new row through an exposed site and release the owners of
        # other sites hit by that same residue. The next round can target
        # a private site of any of the newly released owners.
        for _ in range(2):
            exposed = entire ^ hit
            for i in extra:
                exposed |= masks[i] & ~twice
            targets = [j for j in range(len(points)) if exposed & (1 << j)]
            target = points[rng.choice(targets)]
            candidates = rng.sample(doubles+triples, min(18,len(doubles)+len(triples)))
            choices = []
            for i in candidates:
                if i in extra or target%ps[i]==rows[i]:
                    continue
                incoming = tables[i][target%ps[i]] & ~twice
                partners = [j for j in doubles+triples if masks[j] & incoming and j not in extra]
                if partners:
                    choices.append((i,partners))
            if choices:
                i,partners = rng.choice(choices)
                extra += [i]+partners[:2]
        chosen = light+extra
        active = set(chosen)
        other = 0
        for i,m in enumerate(masks):
            if i not in active:
                other |= m
        bits = entire ^ other
        need = []
        while bits:
            low = bits & -bits
            need.append(points[low.bit_length()-1])
            bits ^= low
        rng.shuffle(need)
        possible = [ps[i] for i in chosen]
        # Longer excursions are interspersed with attempts to repair every hole.
        floor = rng.randint(1,5) if step%19<7 else 0
        for missing in range(floor,max(floor,defect)+2):
            picked = complete(need,possible,missing,rng)
            if picked is None:
                continue
            assigned = dict(picked)
            unfilled = [n for n in need if all(n%p!=r for p,r in picked)]
            spare = [p for p in possible if p not in assigned]
            rng.shuffle(spare)
            assigned.update((p,n%p) for p,n in zip(spare,unfilled))
            for i in chosen:
                rows[i] = assigned.get(ps[i],rows[i])
            break
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("count", type=int)
    parser.add_argument("height", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--steps", type=int, default=3000)
    parser.add_argument("--seed", type=int, default=687)
    parser.add_argument("--fixed", type=int, default=65)
    parser.add_argument("--sat-budget", type=int, default=0)
    a = parser.parse_args()
    data = json.loads(a.source.read_text())[str(a.count)]
    answer = trial(data,a.height,a.steps,a.seed,a.fixed,a.sat_budget)
    if answer:
        a.output.write_text(json.dumps({str(a.count):answer})+"\n",encoding="utf8")
        print("cover",answer["Y"],"step",answer["step"])
    else:
        print("No cover found in",a.steps,"iterations")
