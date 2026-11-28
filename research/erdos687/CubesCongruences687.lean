import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic

namespace CubesCongruences687
open Finset
open scoped Pointwise

def sums {q : ℕ} [NeZero q] : List (ZMod q) → Finset (ZMod q)
  | [] => {0}
  | d :: ds => sums ds + {0,d}

private theorem zero_mem {q : ℕ} [NeZero q] (ds : List (ZMod q)) : 0 ∈ sums ds := by
  induction ds with
  | nil => simp [sums]
  | cons d ds ih =>
    exact zero_add (0 : ZMod q) ▸ (Finset.add_mem_add ih (by simp : (0:ZMod q) ∈ ({0,d}:Finset _)))

theorem growth {q : ℕ} (hq : q.Prime) [NeZero q] (ds : List (ZMod q)) :
    min q ((ds.filter (· != 0)).length+1) ≤ (sums ds).card := by
  induction ds with
  | nil => simp [sums]
  | cons d ds ih =>
    have cd := ZMod.cauchy_davenport hq (s := sums ds) (t := {0,d})
      ⟨0,zero_mem ds⟩ ⟨0,by simp⟩
    by_cases h : d=0
    · subst d
      simpa [sums] using ih
    · have two : ({0,d} : Finset (ZMod q)).card=2 := by simp [Ne.symm h]
      rw [two] at cd
      have len : ((d::ds).filter (· != 0)).length = (ds.filter (· != 0)).length+1 := by
        simp [List.filter_cons,h]
      rw [len,sums]
      omega

theorem nonzero_directions {q : ℕ} (hq : q.Prime) [NeZero q]
    (ds : List (ZMod q)) {r : ZMod q} (miss : r ∉ sums ds) :
    (ds.filter (· != 0)).length + 2 ≤ q := by
  have ne : sums ds ≠ univ := fun e => miss (e ▸ mem_univ r)
  have size := ((sums ds).card_lt_iff_ne_univ).2 ne
  rw [ZMod.card] at size
  have lower := growth hq ds
  omega

end CubesCongruences687
#print axioms CubesCongruences687.growth
#print axioms CubesCongruences687.nonzero_directions
