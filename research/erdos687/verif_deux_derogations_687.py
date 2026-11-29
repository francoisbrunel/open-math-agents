"""Exhaust a two-exception translation without a SAT library."""
from collections import Counter
import json
from pathlib import Path

from extensions_semences_687 import first_primes


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def solve(sites, primes, initial):
    cells = []
    binary = []
    literals = [[] for _ in sites]
    for i,(p, a) in enumerate(zip(primes,initial)):
        masks = [0]*p
        for t,n in enumerate(sites):
            masks[n % p] |= 1 << t
        cells.append(masks)
        pair = (a,(a+1)%p)
        binary.append(masks[pair[0]] | masks[pair[1]])
        for residue in pair:
            for t in indices(masks[residue]):
                literals[t].append((i,residue))
    stats = Counter()

    def dfs(holes, allowed, budget):
        stats["nodes"] += 1
        if not holes:
            return []
        seen = double = 0
        for i in indices(allowed):
            double |= seen & binary[i]
            seen |= binary[i]
        forced = holes & ~seen
        if forced:
            if budget == 0:
                stats["binary hole"] += 1
                return None
            # Some exceptional row must cover ceil(|forced|/budget) of these.
            need = (forced.bit_count()+budget-1)//budget
            points = [sites[t] for t in indices(forced)]
            options = []
            for i in indices(allowed):
                p = primes[i]
                if need == 1:
                    # If two rows are available and only two sites are forced,
                    # one of those rows must hit the first site.
                    residues = [points[0] % p]
                else:
                    counts = Counter(n % p for n in points)
                    residues = [r for r,count in counts.items() if count >= need]
                options.extend((i,r) for r in residues)
            if not options:
                stats["exception capacity"] += 1
                return None
        elif budget:
            # Assign one whole modulus, including all its exceptional residues.
            i = (allowed & -allowed).bit_length()-1
            if i < 0:
                return None
            baseline = (initial[i],(initial[i]+1)%primes[i])
            options = [(i,r) for r,mask in enumerate(cells[i]) if mask & holes or r in baseline]
        else:
            singles = holes & ~double
            if singles:
                fixed = []
                for i in indices(allowed):
                    p, a = primes[i], initial[i]
                    other = (a+1)%p
                    first = bool(cells[i][a] & singles)
                    second = bool(cells[i][other] & singles)
                    if first and second:
                        stats["unit conflict"] += 1
                        return None
                    if first or second:
                        fixed.append((i,a if first else other))
                for i,r in fixed:
                    allowed ^= 1 << i
                    holes &= ~cells[i][r]
                result = dfs(holes,allowed,0)
                return None if result is None else fixed+result
            t = min(indices(holes), key=lambda t: sum((allowed >> i) & 1 for i,_ in literals[t]))
            options = [(i,r) for i,r in literals[t] if allowed & (1 << i)]
        for i,r in options:
            exotic = r not in (initial[i],(initial[i]+1)%primes[i])
            if exotic and budget == 0:
                continue
            result = dfs(holes & ~cells[i][r],allowed ^ (1 << i),budget-exotic)
            if result is not None:
                return [(i,r)]+result
        return None

    answer = dfs((1 << len(sites))-1,(1 << len(primes))-1,2)
    if answer is not None:
        rows = list(initial)
        for i,r in answer:
            rows[i] = r
        assert sum(r not in (a,(a+1)%p) for r,a,p in zip(rows,initial,primes)) <= 2
        assert all(any(n % p == r for p,r in zip(primes,rows)) for n in sites)
    return answer,stats


if __name__ == "__main__":
    rec = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    data = json.loads(Path("PositionsDeuxDerogations5262.json").read_text())
    result,stats = solve(data["sites"],first_primes(200),rec["residues"])
    print(f"sites={len(data['sites'])}, cover={result is not None}, {dict(stats)}",flush=True)
