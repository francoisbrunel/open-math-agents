"""Release lightly constrained rows and repair both ends of a certified cover."""

import argparse
import json
import random
from collections import Counter
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered
from prolonger_orbite_687 import complete


def improve(data, rounds, seed):
    rng = random.Random(seed)
    best = data.copy()
    ps = first_primes(len(best["residues"]))
    H, rows = best["Y"], best["residues"]
    for t in range(rounds):
        owners = [[] for _ in range(H+1)]
        for i, (p, r) in enumerate(zip(ps, rows)):
            for n in range(1+(r-1) % p, H+1, p):
                owners[n].append(i)
        single = Counter(s[0] for s in owners[1:] if len(s)==1)
        released = [i for i in range(len(ps)) if single[i]<=1]
        # Occasionally include some two-private rows as possible packet labels.
        doubles = [i for i in range(len(ps)) if single[i]==2]
        released += rng.sample(doubles, min(t % 6, len(doubles)))
        active = set(released)
        frozen = [i for i in range(len(ps)) if i not in active]
        fresh = [ps[i] for i in released]
        old_ps = [ps[i] for i in frozen]
        old_rs = [rows[i] for i in frozen]
        span = 32
        holes = uncovered(-span, H+span+1, old_ps, old_rs)
        core = [n for n in holes if 1<=n<=H]
        left = [n for n in reversed(holes) if n<=0]
        right = [n for n in holes if n>H]
        ends = sorted(((v-u-1,u,v) for u in left for v in right if v-u-1>=H),
                      reverse=True)
        for width,u,v in ends:
            points = tuple(core+[n for n in left if n>u]+[n for n in right if n<v])
            picked = complete(points, fresh)
            if picked is None:
                continue
            assignment = dict(picked)
            remaining = [n for n in points if all(n%p!=r for p,r in picked)]
            spare = [p for p in fresh if p not in assignment]
            rng.shuffle(spare)
            assert len(remaining)<=len(spare)
            assignment.update((p,n%p) for p,n in zip(spare,remaining))
            rows = [(assignment.get(p,r)-u)%p for p,r in zip(ps,rows)]
            H = width
            assert not uncovered(1,H+1,ps,rows)
            if H>best["Y"]:
                best = dict(x=ps[-1],Y=H,residues=rows)
                print("new cover", ps[-1], H, "at iteration", t, flush=True)
            break
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("rows", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rounds", type=int, default=50)
    parser.add_argument("--seed", type=int, default=687)
    args = parser.parse_args()
    source = json.loads(args.source.read_text())[str(args.rows)]
    best = improve(source, args.rounds, args.seed)
    if best["Y"]>source["Y"]:
        args.output.write_text(json.dumps({str(args.rows): best})+"\n",encoding="utf8")
