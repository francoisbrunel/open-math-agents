"""Check the sharp injective repair budget for single protected centers."""
import argparse
import json
from math import isqrt
from pathlib import Path

from extensions_semences_687 import first_primes, uncovered
from rejouer_certificats_687 import crt, interval_slices


def incidences(data):
    height = data["Y"]
    base = first_primes(len(data["residues"]))
    rows = [[] for _ in range(height + 1)]
    for p, residue in zip(base, data["residues"]):
        for n in range(1 + (residue - 1) % p, height + 1, p):
            rows[n].append(p)
    assert all(rows[1:])
    private = {p: [] for p in base}
    for n, owners in enumerate(rows[1:], 1):
        if len(owners) == 1:
            private[owners[0]].append(n)
    return base, rows, private


def donor_switch(data):
    height = data["Y"]
    primes, rows, private = incidences(data)
    pairs = {tuple(owners) for owners in rows if len(owners) == 2}
    donors = [q for q in primes if q > isqrt(height) and len(private[q]) == 1]
    for c in sorted(range(1, height + 1), key=lambda n: abs(2*n-height-1)):
        if len(rows[c]) != 1:
            continue
        p = rows[c][0]
        if p <= isqrt(height) or len(private[p]) != 2:
            continue
        n = next(n for n in private[p] if n != c)
        for q in donors:
            if tuple(sorted((p, q))) in pairs:
                continue
            d = private[q][0]
            rs = dict(zip(primes, data["residues"]))
            rs[p], rs[q] = d % p, n % q
            assert uncovered(1, height+1, primes, [rs[label] for label in primes]) == [c]
            return c, p, n, q, d
    return None


def donor_certificate(data, result):
    c, p, n, q, d = result
    radius = min(c-1, data["Y"]-c)
    if radius == 0:
        raise ValueError("a positive radius is needed to produce two slices")
    primes = first_primes(len(data["residues"]))
    rows = dict(zip(primes, data["residues"]))
    rows[p], rows[q] = d % p, n % q
    shift = c-radius-1
    residues = [(rows[label]-shift) % label for label in primes]
    a = crt(primes, residues)
    x = primes[-1]
    stop = 2*radius+2
    witnesses = [0]*stop
    for label, residue in reversed(list(zip(primes, residues))):
        for site in range(1+(residue-1) % label, stop, label):
            witnesses[site] = label
    assert [n for n in range(1, stop) if not witnesses[n]] == [radius+1]
    lines = ["import RayonDiviseur687", "namespace CertificatRayon687",
             "open TemoinIntervalle687", "set_option maxRecDepth 32768",
             "set_option maxHeartbeats 16000000", f"private def residue : Nat := {a:#x}"]
    lhs, left = interval_slices(x, x.bit_length(), witnesses, 1, radius+1, 64)
    rhs, right = interval_slices(x, x.bit_length(), witnesses, radius+2, stop, 64)
    lines += lhs + rhs
    lines += [f"theorem certificate : RayonUnite687.good {x} {radius} :=",
              f"  RayonDiviseur687.from_slices (a := residue) (by decide +kernel) {left} {right}",
              "end CertificatRayon687", "#print axioms CertificatRayon687.certificate"]
    return "\n".join(lines) + "\n"


def survey(data, budgets):
    height = data["Y"]
    old = data["residues"]
    base, rows, private = incidences(data)
    primes = first_primes(len(base) + max(budgets))

    best = {}
    candidates = sorted(range(1, height + 1), key=lambda n: abs(2*n-height-1))
    for center in candidates:
        erased = rows[center]
        if min(erased) <= isqrt(height):
            continue
        holes = [(n, p) for p in erased for n in private[p] if n != center]
        counts = [len(private[p]) - (len(erased) == 1) for p in erased]
        needed = max(0, len(holes) - len(erased),
                     max(counts, default=0) + 1 - len(erased))
        for budget in budgets:
            if budget in best or needed > budget:
                continue
            labels = erased + primes[len(old):len(old)+needed]
            assigned = {}

            def assign(site, seen):
                n, owner = site
                for p in labels:
                    if p == owner or p in seen:
                        continue
                    seen.add(p)
                    if p not in assigned or assign(assigned[p], seen):
                        assigned[p] = site
                        return True
                return False

            for site in holes:
                assert assign(site, set())
            rs = dict(zip(base, old))
            for p in labels:
                rs[p] = assigned[p][0] % p if p in assigned else (center+1) % p
            ps = primes[:len(old)+needed]
            assert uncovered(1, height+1, ps, [rs[p] for p in ps]) == [center]
            best[budget] = (min(center-1, height-center), center, ps[-1], erased, holes, assigned)
        if len(best) == len(budgets):
            break
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("seed", nargs="?", type=Path,
                        default=Path(__file__).with_name("ReparationLongue1583_687.json"))
    parser.add_argument("--budgets", nargs="+", type=int, default=[0, 1, 2, 3, 4])
    parser.add_argument("--lean", type=Path, help="write the donor certificate as Lean slices")
    args = parser.parse_args()
    if min(args.budgets) < 0:
        parser.error("budgets must be nonnegative")
    data = next(iter(json.loads(args.seed.read_text()).values()))
    result = donor_switch(data)
    if args.lean:
        if result is None:
            parser.error("no donor switch found for this certificate")
        args.lean.write_text(donor_certificate(data, result), encoding="utf-8")
    if result is not None:
        c, p, n, q, d = result
        print(f"donor R({data['x']})>={min(c-1, data['Y']-c)} center={c} "
              f"{p} reassigned to {d}, {q} reassigned to {n}")
    for budget, result in sorted(survey(data, args.budgets).items()):
        radius, center, cutoff, erased, holes, assigned = result
        changes = {p: n for p, (n, _) in assigned.items()}
        print(f"budget={budget} R({cutoff})>={radius} center={center} erased={erased} "
              f"collateral={holes} repaired={changes}")
