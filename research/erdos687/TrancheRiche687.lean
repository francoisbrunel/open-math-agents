import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TrancheRiche687
open Finset

def row (A m K p r : ℕ) : Finset ℕ :=
  (range (K+1)).filter fun i => A+m*i ≡ r [MOD p]

/-- Count all possible uses of a tail row on a fixed progression,
with its actual modulus in the denominator. -/
theorem row_capacity (A m K p r : ℕ) (unit : p.Coprime m) :
    (row A m K p r).card ≤ K/p+1 := by
  rw [← card_range (K/p+1)]
  apply card_le_card_of_injOn (fun i => i/p)
  · intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le))
  · intro i hi j hj same
    have eq := ((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm
    have res := Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_left_cancel' A eq)
    change i/p = j/p at same
    calc
      i = i%p+p*(i/p) := (Nat.mod_add_div ..).symm
      _ = j%p+p*(j/p) := by rw [show i%p=j%p from res,same]
      _ = j := Nat.mod_add_div ..

/-- The middle primes have to account for the rest of an arbitrary
target stock on the progression, regardless of the tail residues. -/
theorem middle_demand (A m K : ℕ) (a : ℕ → ℕ) (S M T : Finset ℕ)
    (inside : S ⊆ range (K+1)) (units : ∀ p ∈ T, p.Coprime m)
    (cover : ∀ i ∈ S, ∃ p ∈ M ∪ T, A+m*i ≡ a p [MOD p]) :
    S.card ≤ (S.filter fun i => ∃ p ∈ M, A+m*i ≡ a p [MOD p]).card +
      ∑ p ∈ T, (K/p+1) := by
  classical
  let B := S.filter fun i => ∃ p ∈ M, A+m*i ≡ a p [MOD p]
  let F (p : ℕ) := row A m K p (a p)
  have sub : S ⊆ B ∪ T.biUnion F := by
    intro i hi
    obtain ⟨p,hp,hit⟩ := cover i hi
    rcases mem_union.mp hp with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,p,left,hit⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,right,mem_filter.mpr ⟨inside hi,hit⟩⟩)
  have cap : (T.biUnion F).card ≤ ∑ p ∈ T, (K/p+1) :=
    card_biUnion_le.trans (sum_le_sum fun p hp => row_capacity A m K p (a p) (units p hp))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left cap _))

end TrancheRiche687
#print axioms TrancheRiche687.row_capacity
#print axioms TrancheRiche687.middle_demand
