"""Try to extend a residue cover while keeping its first prime rows fixed."""

import argparse
import json
import random
from collections import defaultdict
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits -= bit


def search(primes, residues, fixed, target, limit, seed):
    rng = random.Random(seed)
    points = uncovered(1, target + 1, primes[:fixed], residues[:fixed])
    late = primes[fixed:]
    classes = [defaultdict(int) for _ in late]
    for i, n in enumerate(points):
        for table, p in zip(classes, late):
            table[n % p] |= 1 << i
    moves = [[table[n % p] for table, p in zip(classes, late)] for n in points]
    initial = [table[r] for table, r in zip(classes, residues[fixed:])]
    best = initial.copy()
    fewest = len(points) + 1
    steps = 0
    while steps < limit:
        current = (best if rng.random() < 0.6 else initial).copy()
        count = [0] * len(points)
        banned_until = [-100] * len(late)
        for mask in current:
            for i in indices(mask):
                count[i] += 1
        holes = sum(1 << i for i, c in enumerate(count) if c == 0)
        single = sum(1 << i for i, c in enumerate(count) if c == 1)
        for iteration in range(min(1600, limit - steps)):
            steps += 1
            if holes.bit_count() < fewest:
                best = current.copy()
                fewest = holes.bit_count()
                if not holes:
                    result = residues[:fixed] + [
                        points[next(indices(m))] % p if m else r
                        for m, p, r in zip(current, late, residues[fixed:])
                    ]
                    assert not uncovered(1, target + 1, primes, result)
                    return result, steps, 0
            chosen_hole = rng.choice(list(indices(holes)))
            options = moves[chosen_hole]
            disturb = (iteration < 12 and steps > 1600) or rng.random() < 0.04
            best_gain = None
            candidates = []
            for j, mask in enumerate(options):
                gain = (mask & holes).bit_count() - (current[j] & single).bit_count()
                if iteration < banned_until[j] and gain <= 0:
                    continue
                if disturb:
                    gain += rng.randrange(4)
                if best_gain is None or gain > best_gain:
                    candidates = [j]
                    best_gain = gain
                elif gain == best_gain:
                    candidates.append(j)
            if not candidates:
                break
            j = rng.choice(candidates)
            old, new = current[j], options[j]
            current[j] = new
            banned_until[j] = iteration + rng.randrange(3, 12)
            for i in indices(old):
                bit = 1 << i
                count[i] -= 1
                if count[i] == 1:
                    single |= bit
                elif count[i] == 0:
                    single &= ~bit
                    holes |= bit
            for i in indices(new):
                bit = 1 << i
                count[i] += 1
                if count[i] == 1:
                    single |= bit
                    holes &= ~bit
                elif count[i] == 2:
                    single &= ~bit
    return None, steps, fewest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("target", type=int)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--fixed", type=int, default=113)
    parser.add_argument("--steps", type=int, default=600000)
    parser.add_argument("--seed", type=int, default=7316)
    args = parser.parse_args()
    if not 0 <= args.fixed < args.count or min(args.steps, args.target) < 1:
        parser.error("require 0 <= fixed < count and positive target and steps")
    entry = json.loads(args.certificate.read_text(encoding="utf-8"))[str(args.count)]
    primes = first_primes(args.count)
    residues = entry["residues"]
    if len(residues) != len(primes) or any(not 0 <= r < p for p, r in zip(primes, residues)):
        parser.error("invalid residue vector")
    result, steps, fewest = search(primes, residues, args.fixed, args.target, args.steps, args.seed)
    if result is None:
        print(f"Best trial left {fewest} uncovered after {steps} steps.")
    else:
        print(json.dumps({"steps": steps, "target": args.target, "residues": result}))
