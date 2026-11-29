"""Measure the uniform tail-capacity test on the certified 5261-site interval."""

import json
from math import gcd
from pathlib import Path
from collections import Counter
from itertools import combinations
from math import isqrt, prod

from extensions_semences_687 import first_primes


def prime_flags(size):
    flags = bytearray([1]) * (size + 1)
    flags[:2] = bytes(2)
    for p in range(2, int(size ** 0.5) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(len(range(p*p, size + 1, p)))
    return flags


def best_slice(primes, rows, height, center, cutoff, flags):
    x = primes[-1]
    sign = 1 if height - center >= center - 1 else -1
    scale = 1 if center % 2 == rows[0] else 2
    span = (height - center if sign == 1 else center - 1) // scale
    best = (0, 0, 0, 0, 0)
    for modulus in (2, 6, 30, 210):
        early = [(p, a) for p, a in zip(primes, rows) if modulus % p == 0]
        stocks = Counter(q % modulus for q in range(x + 1, span + 1) if flags[q])
        for c, size in stocks.items():
            if gcd(c, modulus) != 1 or any((center + sign*scale*c) % p == a for p,a in early):
                continue
            first = x + 1 + (c - x - 1) % modulus
            last = span - (span - c) % modulus
            width = (last - first) // modulus
            tail = sum(width // p + 1 for p in primes if p > cutoff)
            demand = size - tail
            if demand > best[0]:
                sites = [center + sign*scale*q for q in range(first, last + 1, modulus) if flags[q]]
                actual = sum(any(n % p == a for p,a in zip(primes,rows) if p <= cutoff
                                 and (center-a) % p != 0 and modulus % p != 0) for n in sites)
                assert actual >= demand and len(sites) == size
                best = (demand, size, modulus, c, actual)
    return best


def check_close_layers():
    x, base, span = 20_000, 19, 16
    flags = prime_flags(2*x)
    q = next(q for q in range(x+1, 2*x-span) if flags[q] and sum(flags[q:q+span+1]) >= 4)
    cofactors = [v for v in range(q, q+span+1) if flags[v]]
    sites = [base**j * v for j in range(1, 4) for v in cofactors]
    cutoff = max(base**3, (base**2-1)*span)
    maximum = max(max(Counter(n % p for n in sites).values())
                  for p in range(cutoff+1, x+1) if flags[p])
    assert maximum <= 2
    print(f"close layers: cofactors={cofactors}, {cutoff}<p<={x}, maximum={maximum}")


def check_exclusive_sites(primes, rows, height, center, low, high):
    assigned = list(zip(primes, rows))
    holes = [n for n in range(1, height+1)
             if all(n % p != (a if p <= low else center % p) for p, a in assigned)]
    exclusive = 0
    incidences = 0
    for n in holes:
        owners = [p for p, a in assigned if n % p == a]
        tail_hits = sum(p > high for p in owners)
        if not tail_hits:
            assert owners and all(low < p <= high and n % p != center % p for p in owners)
            exclusive += 1
        incidences += tail_hits
    assert len(holes) <= exclusive + incidences
    print(f"b={center}, band=({low},{high}], comparison holes={len(holes)}, "
          f"terminal incidences={incidences}, exclusively middle={exclusive}")


def prime_divisors(n):
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        if p*p > n:
            break
    if n > 1:
        yield n


def check_separated_layers():
    x, base = 4_000_000, 3
    moduli = (7, 11, 13, 17)
    modulus = prod(moduli)
    flags = prime_flags(13*x//10)
    cofactors = []
    for word in range(4):
        residues = [pow(base, d, r) if word & (1 << (i//2)) else 1
                    for i, (r, d) in enumerate(zip(moduli, (-1, 1, -1, 1)))]
        c = sum(b * (modulus//r) * pow(modulus//r, -1, r)
                for b, r in zip(residues, moduli)) % modulus
        lo = 11*x//10
        cofactors.append(next(q for q in range(lo+(c-lo)%modulus, 13*x//10+1, modulus)
                              if flags[q] and q not in cofactors))
    sites = [v*base**j for v in cofactors for j in (1, 2)]
    gaps = [abs(a-b) for a,b in combinations(sites, 2)]
    assert all(gap and all(not x//2 < p <= x for p in prime_divisors(gap)) for gap in gaps)
    print(f"separated layers: cofactors={cofactors}, {len(gaps)} gaps checked, {x//2}<p<={x}")


if __name__ == "__main__":
    rec = json.loads(Path("Couverture1223_5261.json").read_text())["200"]
    H = rec["Y"]
    ps = first_primes(200)
    flags = prime_flags(H)
    for b in (1, 2, 1223, 2631, 4000, 5261):
        for y in (600, 900):
            bound, total, step, residue, actual = best_slice(ps, rec["residues"], H, b, y, flags)
            print(f"b={b}, y={y}, required={bound}, stock={total}, modulus={step}, "
                  f"class={residue}, actual={actual}")
    check_close_layers()
    check_separated_layers()
    for b in (1, 2631, 5261):
        check_exclusive_sites(ps, rec["residues"], H, b, 19, 600)
