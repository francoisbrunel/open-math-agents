"""Extend a verified interval on both sides, keeping only the best full certificate."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
from random import Random

from elimination_terminale_687 import extended_certificate, read_witness
from paquets_sat_687 import pack


def release(primes, count, trial, rng):
    if not 1 <= count <= len(primes):
        raise ValueError("free-prime count must be between 1 and the number of primes")
    if trial == 0:
        return primes[:-count], primes[-count:]
    # Keep some large-prime freedom and sample additional labels from
    # the same witness further down the list, including isolated rows.
    fixed_tail = count // 2
    stop = len(primes) - fixed_tail
    start = min(len(primes) // 3, len(primes) - count)
    chosen = set(rng.sample(primes[start:stop], count - fixed_tail)) | set(primes[stop:])
    return [p for p in primes if p not in chosen], [p for p in primes if p in chosen]


def extend(source, counts, rounds, conflicts, mixes):
    residue, primes = read_witness(source)
    height = int(re.search(r"_(\d+)$", source.stem)[1])
    best = None
    rng = Random(687)
    for _ in range(rounds):
        improved = False
        for count in counts:
            for trial in range(mixes+1):
                early, late = release(primes, count, trial, rng)
                order = early+late
                for origin in (0, -1, -4, 4, -8, 8, -16, 16):
                    base = residue-origin
                    seed = [base % p for p in order]
                    with redirect_stdout(StringIO()):
                        result = pack(order, seed, len(early), 1, height+2,
                                      "cadical195", conflicts, 0)
                    if result is None:
                        continue
                    rows = dict(zip(late, result[len(early):]))
                    name, proof = extended_certificate(base, primes, early, rows, height+1)
                    best = (name, proof)
                    height = int(name.rsplit("_", 1)[1])
                    residue = int(re.search(r"def residue : Nat := (0x[0-9a-f]+)", proof)[1], 16)
                    print(f"{name}, free primes {count}, mix {trial}, origin {origin}", flush=True)
                    improved = True
                    break
                if improved:
                    break
            if improved:
                break
        if not improved:
            break
    if best:
        dest = Path(best[0]+".lean")
        if not dest.exists():
            dest.write_text(best[1], encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("counts", nargs="+", type=int)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--conflicts", type=int, default=4000)
    parser.add_argument("--mixes", type=int, default=0)
    args = parser.parse_args()
    extend(args.source, args.counts, args.rounds, args.conflicts, args.mixes)
