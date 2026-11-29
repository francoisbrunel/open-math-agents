import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace LocalisationIntermediaire687
open Finset

/-- The primes in the selected band whose assigned residue differs from the anchor. -/
def moved (x w y A : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  x.primesLE.filter fun p => w < p ∧ p ≤ y ∧ ¬ a p ≡ A [MOD p]

/-- Discard all terminal primes, even if every one changes. The remainder
requires this much total capacity from distinct intermediate primes. -/
theorem count_middle (x w y A : ℕ) (a : ℕ → ℕ) (f : ℕ → ℝ) (d c : ℝ)
    (nonneg : ∀ p ∈ x.primesLE, 0 ≤ f p)
    (demand : d ≤ ∑ p ∈ moved x w x A a, f p)
    (cap : ∀ p ∈ moved x w y A a, f p ≤ c) :
    d - ∑ p ∈ x.primesLE.filter (fun p => y < p), f p ≤
      (moved x w y A a).card * c := by
  classical
  let M := moved x w y A a
  let T := x.primesLE.filter fun p => y < p
  have sub : moved x w x A a ⊆ M ∪ T := by
    intro p hp
    obtain ⟨prime,lo,_,diff⟩ := mem_filter.mp hp
    by_cases middle : p ≤ y
    · exact mem_union_left _ (mem_filter.mpr ⟨prime,lo,middle,diff⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨prime,by omega⟩)
  have dis : Disjoint M T := by
    apply disjoint_left.mpr
    intro p hm ht
    exact (not_lt_of_ge (mem_filter.mp hm).2.2.1) (mem_filter.mp ht).2
  have bound := sum_le_sum_of_subset_of_nonneg sub (f := f) (by
    intro p hp _
    rcases mem_union.mp hp with hm | ht
    · exact nonneg p (mem_filter.mp hm).1
    · exact nonneg p (mem_filter.mp ht).1)
  rw [sum_union dis] at bound
  have mid : ∑ p ∈ M, f p ≤ M.card * c := by
    calc
      _ ≤ ∑ _p ∈ M, c := sum_le_sum fun p hp => cap p hp
      _ = _ := by simp [nsmul_eq_mul]
  change d - ∑ p ∈ T, f p ≤ M.card * c
  linarith

end LocalisationIntermediaire687
#print axioms LocalisationIntermediaire687.count_middle
