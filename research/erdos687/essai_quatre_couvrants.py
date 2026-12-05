"""Count genuine holes and the certified four-prime event for explicit rows."""

import argparse
from math import floor, isqrt, log

import numpy as np


def primes_up_to(x):
    sieve = np.ones(x + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, isqrt(x) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    return [int(p) for p in np.flatnonzero(sieve)]


def mesh_index(p, x):
    """Return k such that k < 600 log_x(p)/(1.996/2) <= k+1."""
    location = 300000 * log(p) / (499 * log(x))
    k = floor(location)
    if abs(location - round(location)) < 1e-7:
        edge = round(location)
        k = edge if pow(p, 300000) > pow(x, 499 * edge) else edge - 1
    return k


def allowed(i, j):
    u, z = 200 + i, 200 + j
    upper = 1200 - 3 * (z + 1) - 1
    bmax = 1200 - u - z
    num = upper * (bmax - 302) * u
    den = 300 * (bmax - upper) * (bmax - u)
    return 0 <= i < j < 100 and upper > 300 and num > den


def assignment(primes, height, fixed_through):
    rows = {}
    live = np.arange(1, height + 1, dtype=np.int64)
    for p in primes:
        residues = live % p
        a = 0 if p <= fixed_through else int(np.bincount(residues, minlength=p).argmax())
        rows[p] = a
        live = live[residues != a]
    return rows, live.size


def selected_sites(primes, rows, bins, height):
    # Arrays use site indices 1 through height.
    first = np.zeros(height + 1, dtype=np.int32)
    high1 = np.zeros_like(first)
    high2 = np.zeros_like(first)
    for p in primes:
        k = bins[p]
        if k >= 600:
            break
        stripe = slice(rows[p] or p, None, p)
        if k < 300:
            chunk = first[stripe]
            chunk[chunk == 0] = p
        else:
            h1, h2 = high1[stripe], high2[stripe]
            h2[(h1 != 0) & (h2 == 0)] = k + 1
            h1[h1 == 0] = k + 1
    found = np.zeros(height + 1, dtype=bool)
    for p in primes:
        j = bins[p] - 200
        if not 0 <= j < 100:
            continue
        owners = np.zeros(primes[-1] + 1, dtype=bool)
        for r in primes:
            owners[r] = allowed(bins[r] - 200, j)
        stripe = slice(rows[p] or p, None, p)
        second = high2[stripe]
        found[stripe] |= owners[first[stripe]] & (second > 0) & (second <= 1200 - 3 * (201 + j) - 1)
    return found


def count_event(primes, rows, bins, height):
    return int(np.count_nonzero(selected_sites(primes, rows, bins, height)))


def favor_four(primes, bins, height):
    """Keep the low rows zero and greedily complete eligible four-hit sites."""
    low = [p for p in primes if bins[p] < 300]
    rows = {p: 0 for p in low}
    first = np.zeros(height + 1, dtype=np.int32)
    for p in low:
        stripe = first[p::p]
        stripe[stripe == 0] = p
    deadline = np.zeros(height + 1, dtype=np.int16)
    for p in low:
        j = bins[p] - 200
        if not 0 <= j < 100:
            continue
        owners = np.zeros(primes[-1] + 1, dtype=bool)
        for r in low:
            owners[r] = allowed(bins[r] - 200, j)
        upper = 1200 - 3 * (201 + j) - 1
        stripe = deadline[p::p]
        np.maximum(stripe, np.where(owners[first[p::p]], upper, 0), out=stripe)
    # Eligible sites already have a lower hit. The remaining holes are disjoint.
    live = np.flatnonzero(first[1:] == 0) + 1
    targets = np.flatnonzero(deadline)
    hits = np.zeros(targets.size, dtype=np.int8)
    for p in primes:
        if bins[p] < 300:
            continue
        active = (hits < 2) & (deadline[targets] >= bins[p] + 1)
        residues = targets % p
        close = np.bincount(residues[active & (hits == 1)], minlength=p)
        seed = np.bincount(residues[active & (hits == 0)], minlength=p)
        hole_residues = live % p
        cover = np.bincount(hole_residues, minlength=p)
        # Lexicographic objective; smallest residue breaks the final tie.
        a = int(np.lexsort((-np.arange(p), cover, seed, close))[-1])
        rows[p] = a
        hits[active & (residues == a)] += 1
        live = live[hole_residues != a]
    assert int(np.count_nonzero(hits == 2)) == count_event(primes, rows, bins, height)
    return live.size, int(np.count_nonzero(hits == 2)), targets.size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="+")
    for x in parser.parse_args().x:
        if x < 3:
            parser.error("x must be at least three")
        # Correct the floating estimate by exact integer comparisons.
        height = floor(x ** (499 / 250))
        target = x**499
        while height**250 > target:
            height -= 1
        while (height + 1) ** 250 <= target:
            height += 1
        primes = primes_up_to(x)
        bins = {p: mesh_index(p, x) for p in primes}
        low = max((p for p in primes if bins[p] < 300), default=0)
        for name, fixed in (("zero", x), ("greedy", 0), ("low-zero", low)):
            rows, holes = assignment(primes, height, fixed)
            four = count_event(primes, rows, bins, height)
            print(f"{x=} {height=} {name=} {holes=} selected_four={four}")
        holes, four, pairs = favor_four(primes, bins, height)
        print(f"{x=} {height=} name='favor-four' {holes=} selected_four={four} eligible={pairs}")


if __name__ == "__main__":
    main()
