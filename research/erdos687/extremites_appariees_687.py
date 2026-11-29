"""Exact anchored extension of the 5261 seed when each fresh row hits at most one hole per side."""
from functools import lru_cache
import argparse
import json
from pathlib import Path

from extensions_semences_687 import first_primes


def pair_witness(left, right, primes, needed):
    if needed <= 0:
        return ()
    rows = []
    for u in left:
        options = [(j, k) for j, v in enumerate(right)
                   for k, p in enumerate(primes) if (v - u) % p == 0]
        if options:
            rows.append((u, options))
    rows.sort(key=lambda item: len(item[1]))

    @lru_cache(None)
    def choose(i, used_right, used_primes, need):
        if not need:
            return ()
        if len(rows) - i < need or len(right) - used_right.bit_count() < need:
            return None
        u, options = rows[i]
        for j, k in options:
            if used_right & (1 << j) or used_primes & (1 << k):
                continue
            tail = choose(i + 1, used_right | (1 << j), used_primes | (1 << k), need - 1)
            if tail is not None:
                return ((u, right[j], primes[k]),) + tail
        return choose(i + 1, used_right, used_primes, need)

    return choose(0, 0, 0, needed)


def solve(source, count):
    primes = first_primes(len(source["residues"]) + count)
    old = dict(zip(primes, source["residues"]))
    fresh = primes[len(old):]
    def is_hole(n):
        return all(n % p != a for p, a in old.items())

    left, right = [], []
    offset = 0
    while len(left) <= count or len(right) <= count:
        if len(left) <= count and is_hole(-offset):
            left.append(-offset)
        n = source["Y"] + 1 + offset
        if len(right) <= count and is_hole(n):
            right.append(n)
        offset += 1
    if max(left[0] - left[-1], right[-1] - right[0]) >= fresh[0]:
        raise ValueError("single hit on each side requires a shorter side span")
    windows = sorted(((right[j] - left[i] - 1, i, j)
                      for i in range(count + 1) for j in range(count + 1)), reverse=True)
    singles = max(h for h, i, j in windows if i + j <= count)
    for h, i, j in windows:
        pairs = pair_witness(left[:i], right[:j], fresh, i + j - count)
        if pairs is None:
            continue
        fixed = {p: u % p for u, v, p in pairs}
        leftover = [n for n in left[:i] + right[:j] if all(n % p != a for p, a in fixed.items())]
        spare = [p for p in fresh if p not in fixed]
        assert len(leftover) <= len(spare)
        fixed.update((p, n % p) for p, n in zip(spare, leftover))
        rows = [((old | fixed).get(p, 0) - left[i]) % p for p in primes]
        assert all(any(n % p == a for p, a in zip(primes, rows)) for n in range(1, h + 1))
        return dict(x=primes[-1], Y=h, singles=singles, left=left[i]+1, right=right[j]-1,
                    pairs=pairs, residues=rows)
    raise AssertionError("the unextended seed is feasible")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[16, 50])
    parser.add_argument("--lean", type=Path, help="write full interval certificates for these counts")
    args = parser.parse_args()
    if any(n < 1 for n in args.counts):
        parser.error("reserve sizes must be positive")
    source = json.loads(Path(__file__).with_name("Couverture1223_5261.json").read_text())["200"]
    data = {}
    for count in args.counts:
        result = solve(source, count)
        data[str(len(result["residues"]))] = result
        print(f'{count} fresh primes, x={result["x"]}, anchored maximum={result["Y"]}, '
              f'singleton maximum={result["singles"]}, pairs={len(result["pairs"])}')
    if args.lean:
        from rejouer_certificats_687 import generate
        args.lean.write_text(generate(data, sorted(map(int, data)), "CertificatExtremites687", 64),
                             encoding="utf8")
