"""Traverse one-hole configurations by moving rows with at most one private point."""

import argparse
import json
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def traverse(primes, seed, lo, height, limit, ceiling=1):
    current = list(seed)
    owners = [0]*height
    private = [set() for _ in primes]
    for i,(p,r) in enumerate(zip(primes,current)):
        for n in range((r-lo)%p,height,p):
            owners[n] |= 1 << i
    holes = []
    for n,mask in enumerate(owners):
        if mask == 0:
            holes.append(n)
        elif mask.bit_count() == 1:
            private[mask.bit_length()-1].add(n)
    if len(holes) != 1:
        raise ValueError("one initially uncovered point required")
    bits = max(primes).bit_length()
    initial_key = sum(r << (i*bits) for i,r in enumerate(current))
    visited = {initial_key}

    def move(i,target):
        p,old = primes[i],current[i]
        for n in range((old-lo)%p,height,p):
            mask = owners[n] ^ (1 << i)
            owners[n] = mask
            if mask == 0:
                private[i].remove(n)
            elif mask.bit_count() == 1:
                private[mask.bit_length()-1].add(n)
        for n in range((target-lo)%p,height,p):
            mask = owners[n]
            if mask == 0:
                private[i].add(n)
            elif mask.bit_count() == 1:
                private[mask.bit_length()-1].remove(n)
            owners[n] = mask | (1 << i)
        current[i] = target

    def choices(missing):
        options = []
        for i,owned in enumerate(private):
            if len(owned) > ceiling:
                continue
            p = primes[i]
            for new in {(lo+n)%p for n in missing}:
                remaining = sum((lo+n)%p != new for n in missing) + len(owned)
                if remaining <= ceiling:
                    options.append((remaining,i,new))
        return iter(sorted(options))

    start = tuple(holes)
    stack = [(start,initial_key,choices(start),None)]
    while stack:
        missing,key,options,previous = stack[-1]
        candidate = next(options,None)
        if candidate is None:
            stack.pop()
            if previous is not None:
                move(*previous)
            continue
        remaining,i,new = candidate
        old = current[i]
        assert new != old
        next_key = key ^ ((old^new) << (i*bits))
        if next_key in visited:
            continue
        if remaining == 0:
            move(i,new)
            assert not uncovered(lo,lo+height,primes,current)
            return list(current),len(visited),True
        if len(visited) >= limit:
            return None,len(visited),False
        next_holes = tuple(n for n in missing if (lo+n)%primes[i] != new) + tuple(private[i])
        assert len(next_holes) == remaining
        move(i,new)
        visited.add(next_key)
        stack.append((next_holes,next_key,choices(next_holes),(i,old)))
    return None,len(visited),True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=50000)
    parser.add_argument("--ceiling",type=int,choices=(1,2),default=1)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    primes = first_primes(200)
    data = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    for lo in (1,0):
        height = data["Y"]+1
        rows, count, complete = traverse(primes,data["residues"],lo,height,args.limit,args.ceiling)
        print(f"left {lo}: {count} states with at most {args.ceiling} holes,"
              f" exhausted={complete and rows is None},"
              f" cover={rows is not None}",flush=True)
        if rows is not None:
            left,right = lo-1,lo+height
            while any(left%p==r for p,r in zip(primes,rows)):
                left -= 1
            while any(right%p==r for p,r in zip(primes,rows)):
                right += 1
            height = right-left-1
            rows = [(r-left)%p for p,r in zip(primes,rows)]
            assert not uncovered(1,height+1,primes,rows)
            with args.output.open("x",encoding="ascii") as out:
                json.dump({"200":{"x":primes[-1],"Y":height,"residues":rows}},out)
            print(f"Checked covered length {height}.",flush=True)
            break
