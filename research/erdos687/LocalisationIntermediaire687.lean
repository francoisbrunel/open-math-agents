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

/-- Start with the holes of a comparison cover in which all rows above w
pass through A, then restore the actual terminal rows. Every possible
actual owner of a surviving site is a changed intermediate prime. -/
theorem exclusive_sites (x w y A : ℕ) (a : ℕ → ℕ) (S : Finset ℕ)
    (avoid : ∀ n ∈ S, ∀ p ∈ x.primesLE,
      ¬ n ≡ (if p ≤ w then a p else A) [MOD p]) :
    ∃ E ⊆ S, (∀ n ∈ E, ∀ p ∈ x.primesLE, n ≡ a p [MOD p] →
        p ∈ moved x w y A a) ∧
      S.card ≤ E.card + ∑ p ∈ x.primesLE.filter (fun p => y < p),
        (S.filter fun n => n ≡ a p [MOD p]).card := by
  classical
  let T := x.primesLE.filter fun p => y < p
  let F (p : ℕ) := S.filter fun n => n ≡ a p [MOD p]
  let E := S \ T.biUnion F
  refine ⟨E, sdiff_subset, ?_, ?_⟩
  · intro n hn p hp hit
    obtain ⟨hS,out⟩ := mem_sdiff.mp hn
    have comp := avoid n hS p hp
    by_cases low : p ≤ w
    · exact (comp (by simpa [low] using hit)).elim
    have upper : p ≤ y := by
      by_contra! hi
      exact out (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hi⟩,mem_filter.mpr ⟨hS,hit⟩⟩)
    refine mem_filter.mpr ⟨hp, Nat.lt_of_not_ge low, upper, ?_⟩
    intro same
    exact comp (by simpa [low] using hit.trans same)
  · have sub : S ⊆ E ∪ T.biUnion F := by
      intro n hn
      by_cases covered : n ∈ T.biUnion F
      · exact mem_union_right _ covered
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,covered⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))

end LocalisationIntermediaire687
#print axioms LocalisationIntermediaire687.count_middle
#print axioms LocalisationIntermediaire687.exclusive_sites
