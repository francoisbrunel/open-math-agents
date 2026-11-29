"""Plant evenly spaced uncovered sites in the certified finite covering."""
import argparse
import json
from collections import Counter
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def plant(seed, count):
    height = seed["Y"]
    residues = seed["residues"].copy()
    primes = first_primes(len(residues))
    if not 1 <= count < height:
        raise ValueError("the number of centers must lie between 1 and height-1")
    assert not uncovered(1, height + 1, primes, residues)
    masks = [0] * (height + 1)
    for index, (prime, residue) in enumerate(zip(primes, residues)):
        for n in range(1 + (residue - 1) % prime, height + 1, prime):
            masks[n] |= 1 << index
    centers = []
    erased = 0
    early = (1 << sum(p <= count for p in primes)) - 1
    width = max(1, height // (8 * (count + 1)))
    for i in range(1, count + 1):
        target = i * (height + 1) // (count + 1)
        window = range(max(1, target - width), min(height, target + width) + 1)
        eligible = [n for n in window if not masks[n] & early and n not in centers]
        if not eligible:
            raise ValueError("one prescribed window has no eligible center")

        def score(n):
            retained = ~(erased | masks[n])
            exposure = sum(not (mask & retained) for mask in masks[1:])
            return exposure, abs(target - n), n

        center = min(eligible, key=score)
        centers.append(center)
        erased |= masks[center]
    wanted = set(centers)
    holes = {n for n in range(1, height + 1) if not masks[n] & ~erased} - wanted

    def repair(prime):
        blocked = {c % prime for c in centers}
        loads = Counter(n % prime for n in holes if n % prime not in blocked)
        residue = max(loads, key=lambda r: (loads[r], -r)) if loads else next(
            r for r in range(prime) if r not in blocked)
        holes.difference_update([n for n in holes if n % prime == residue])
        return residue

    for i, prime in enumerate(primes):
        if erased & (1 << i):
            residues[i] = repair(prime)
    extra = 0
    while holes:
        prime = first_primes(len(primes) + 1)[-1]
        residues.append(repair(prime))
        primes.append(prime)
        extra += 1
    assert uncovered(1, height + 1, primes, residues) == sorted(centers)
    return sorted(centers), primes[-1], erased.bit_count(), extra


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("counts", nargs="*", type=int, default=[1, 2, 4, 8])
    args = parser.parse_args()
    seed = json.loads(Path(__file__).with_name("ReparationLongue1583_687.json").read_text())["250"]
    for k in args.counts:
        centers, cutoff, erased, added = plant(seed, k)
        ends = [0, *centers, seed["Y"] + 1]
        shortest = min(b - a - 1 for a, b in zip(ends, ends[1:]))
        print(f"k={k} x={cutoff} erased={erased} extra={added} shortest={shortest} centers={centers}")
