"""Construct longer covers by completing near-covers from the one-hole component."""

from collections import defaultdict
from functools import lru_cache
import argparse
import json
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered
from reconfiguration_un_trou_687 import component


def complete(points, fresh, holes=0, rng=None):
    """Pick multi-site rows first. Reserve unused rows for the remaining sites."""
    required = len(points) - len(fresh) - holes
    if required <= 0:
        return ()
    rows = []
    for p in fresh:
        bins = defaultdict(list)
        for i, n in enumerate(points):
            bins[n % p].append(i)
        groups = [(sum(1 << i for i in group), r) for r, group in bins.items()
                  if len(group) > 1]
        if groups:
            rows.append((p, groups))
    if rng is not None:
        rng.shuffle(rows)
        for _, groups in rows:
            rng.shuffle(groups)
    rows.sort(key=lambda pair: (-max(m.bit_count() for m, _ in pair[1]), len(pair[1])))
    capacity = [0] * (len(rows) + 1)
    for i in reversed(range(len(rows))):
        capacity[i] = capacity[i+1] + max(m.bit_count()-1 for m, _ in rows[i][1])

    def select(i, taken, need):
        if need <= 0:
            return ()
        if capacity[i] < need:
            return None
        p, groups = rows[i]
        for mask, r in groups:
            gain = (mask & ~taken).bit_count() - 1
            if gain > 0:
                tail = select(i+1, taken | mask, need-gain)
                if tail is not None:
                    return ((p,r),) + tail
        return select(i+1, taken, need)

    return select(0, 0, required)


def extend_orbit(states, count, threshold, margin):
    primes = first_primes(200 + count)
    fresh = primes[200:]
    best = None

    @lru_cache(maxsize=4096)
    def packets(points):
        return complete(points, fresh)

    for state in states:
        holes = uncovered(-margin, 5263 + margin, primes[:200], state)
        for cut in [n for n in holes if n <= 0]:
            # Test the longest interval in each distinct residual configuration.
            for end in (n for n in holes if n >= max(5262, cut+threshold+2)):
                points = tuple(n for n in holes if cut < n < end)
                # Each fresh row hits at most one hole on each wing, plus
                # the single possible interior hole.
                if len(points) > 2 * count + 1:
                    break
                chosen = packets(points)
                if chosen is None:
                    break
                assigned = dict(chosen)
                rest = [n for n in points if all(n % p != r for p, r in chosen)]
                spare = [p for p in fresh if p not in assigned]
                assert len(rest) <= len(spare)
                assigned.update((p,n % p) for p,n in zip(spare,rest))
                residues = [(r-cut) % p for p,r in zip(primes,state)]
                residues += [(assigned.get(p,0)-cut) % p for p in fresh]
                threshold = end-cut-1
                assert not uncovered(1, threshold+1, primes, residues)
                best = dict(x=primes[-1], Y=threshold, residues=residues,
                            interval=[cut+1,end-1], packets=chosen)
                print("witness", count, threshold, best["interval"], flush=True)
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("threshold", type=int)
    parser.add_argument("--margin", type=int, default=600)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    primes = first_primes(200)
    if not 1 <= args.count or not 1 <= args.margin < 1229:
        parser.error("use a positive reserve and a wing shorter than the first fresh prime")
    seed = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    states = set()
    for start in (0, 1):
        component(start, 5262, primes, seed["residues"], lambda state: states.add(tuple(state)))
    result = extend_orbit(sorted(states), args.count, args.threshold, args.margin)
    if result and args.output:
        args.output.write_text(json.dumps({str(200+args.count): result})+"\n", encoding="utf8")
