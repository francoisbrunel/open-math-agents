"""Reproduce the 4800-site cover and its seven marked sites, optionally emit Lean."""

import argparse
from pathlib import Path

import numpy as np

from essai_quatre_couvrants import allowed, mesh_index, primes_up_to, selected_sites


X, START, LENGTH = 1543, 516966, 4800
CENTERS = [518719, 519593, 519061, 519707, 518687, 519571, 520013]
PAIRS = [(47, 53), (59, 61), (67, 71), (73, 79), (83, 89), (97, 101), (103, 107)]


def build():
    primes = primes_up_to(X)
    rows = {p: 0 for p in primes if p <= 43}
    for n, pair in zip(CENTERS, PAIRS):
        rows.update({p: n % p for p in pair})
    live = np.arange(START, START + LENGTH)
    for p, a in rows.items():
        live = live[live % p != a]
    for p in primes:
        if p not in rows:
            rem = live % p
            rows[p] = int(np.bincount(rem, minlength=p).argmax())
            live = live[rem != rows[p]]
    assert live.size == 0
    owners = [next(p for p in primes if n % p == rows[p]) for n in range(START, START + LENGTH)]
    residue, modulus = 0, 1
    for p in primes:
        residue += modulus * (((rows[p] - residue) * pow(modulus, -1, p)) % p)
        modulus *= p
    assert all(residue % p == rows[p] for p in primes)
    bins = {p: mesh_index(p, X) for p in primes}
    selected = selected_sites(primes, rows, bins, START + LENGTH - 1)
    assert len(set(CENTERS)) == 7 and all(selected[n] for n in CENTERS)
    witnesses = []
    for n, (r, s) in zip(CENTERS, PAIRS):
        p = owners[n - START]
        z = next(z for z in primes if z > p and n % z == rows[z]
                 and allowed(bins[p] - 200, bins[z] - 200)
                 and 300 <= bins[r] <= bins[s] < 1200 - 3 * (bins[z] + 1) - 1)
        witnesses.append((n, p, z, r, s))
    for p in {p for _, *four in witnesses for p in four}:
        k = bins[p]
        assert X**(499*k) < p**300000 <= X**(499*(k+1))
    return residue, owners, witnesses, bins


def join_slices(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(appendSlice {join_slices(names[:mid])} {join_slices(names[mid:])})"


def emit(residue, owners, witnesses, bins):
    lines = ["import TemoinIntervalle687", "import BoitesQuatre687",
             "import Mathlib.Data.Nat.Prime.Defs", "import Mathlib.Data.Nat.ModEq",
             "import Mathlib.Data.Fintype.Basic", "", "namespace BlocQuatre1543",
             "open TemoinIntervalle687", "set_option maxRecDepth 32768",
             "set_option maxHeartbeats 16000000", "", f"def residue : Nat := {residue:#x}"]
    names = []
    for offset in range(0, LENGTH, 64):
        lo = START + offset
        word = sum(p << (11*j) for j, p in enumerate(owners[offset:offset+64]))
        names.append(f"s{lo}")
        lines.append(f"private theorem s{lo} : Slice 1543 residue {lo} {lo+64} := "
                     f"slice (len := 64) (word := {word:#x}) (bits := 11) (by decide +kernel)")
    lines += ["", f"theorem covered : Slice 1543 residue {START} {START+LENGTH} :=",
              "  " + join_slices(names), "",
              "theorem prime_cover {n : Nat} (lo : 516966 ≤ n) (hi : n < 521766) :",
              "    ∃ p ≤ 1543, p.Prime ∧ n % p = residue % p := by",
              "  obtain ⟨d,hd,hx,hit⟩ := covered n lo hi",
              "  exact ⟨d.minFac, (Nat.minFac_le (by omega)).trans hx,",
              "    Nat.minFac_prime (by omega), Nat.ModEq.of_dvd (Nat.minFac_dvd d) hit⟩", "",
              "def center (n p z r s : Nat) : Prop :=",
              "  518566 ≤ n ∧ n < 520166 ∧ p < z ∧ z < r ∧ r < s ∧ s ≤ 1543 ∧",
              "  p.Prime ∧ z.Prime ∧ r.Prime ∧ s.Prime ∧",
              "  n % p = residue % p ∧ n % z = residue % z ∧",
              "  n % r = residue % r ∧ n % s = residue % s ∧",
              "  ∀ d : Fin p, 2 ≤ d.val → n % d.val ≠ residue % d.val", "",
              "theorem centers :"]
    lines += ["    " + " ∧\n    ".join("center " + " ".join(map(str, w)) for w in witnesses)
              + " := by\n  unfold center\n  repeat' apply And.intro\n  all_goals decide +kernel", "",
              "-- Bin membership is also checked with exact powers below.",
              "theorem selected_bins :"]
    cells = []
    for _, p, z, r, s in witnesses:
        i, j = bins[p]-200, bins[z]-200
        cells.append(f"(0 < BoitesQuatre687.cell {i} {j} ∧ 300 ≤ {bins[r]} ∧ "
                     f"{bins[r]} ≤ {bins[s]} ∧ {bins[s]+1} ≤ {1200-3*(bins[z]+1)-1})")
    lines += ["    " + " ∧\n    ".join(cells) + " := by decide +kernel", "",
              "def inBin (p k : Nat) : Prop :=",
              "  1543 ^ (499*k) < p ^ 300000 ∧ p ^ 300000 ≤ 1543 ^ (499*(k+1))", "",
              "theorem prime_bins :"]
    used = sorted({p for _, *four in witnesses for p in four})
    lines += ["    " + " ∧\n    ".join(f"inBin {p} {bins[p]}" for p in used)
              + " := by\n  unfold inBin\n  repeat' apply And.intro\n  all_goals decide +kernel", "",
              "end BlocQuatre1543", "#print axioms BlocQuatre1543.covered", "#print axioms BlocQuatre1543.prime_cover",
              "#print axioms BlocQuatre1543.centers", "#print axioms BlocQuatre1543.selected_bins",
              "#print axioms BlocQuatre1543.prime_bins"]
    Path(__file__).with_name("BlocQuatre1543.lean").write_text("\n".join(lines)+"\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", action="store_true")
    args = parser.parse_args()
    result = build()
    if args.emit_lean:
        emit(*result)
    for w in result[2]:
        print(*w)
