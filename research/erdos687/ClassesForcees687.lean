import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace ClassesForcees687
open Finset

/-- Every site of a candidate row that is not chosen must be covered by
another prime. Summing upper bounds for those intersections certifies a
row that every completion must choose. Residues are represented by n % p. -/
theorem force_row (T B : Finset ℕ) (rows : ℕ → ℕ) (p c : ℕ)
    (cover : ∀ n ∈ T, ∃ r ∈ B, n % r = rows r)
    (cap : ℕ → ℕ)
    (pair : ∀ r ∈ B.erase p,
      (T.filter fun n => n % p = c ∧ n % r = rows r).card ≤ cap r)
    (large : (∑ r ∈ B.erase p, cap r) < (T.filter fun n => n % p = c).card) :
    rows p = c := by
  classical
  by_contra ne
  let both := fun r => T.filter fun n => n % p = c ∧ n % r = rows r
  have inc : (T.filter fun n => n % p = c) ⊆ (B.erase p).biUnion both := by
    intro n hn
    obtain ⟨ht,hc⟩ := mem_filter.mp hn
    obtain ⟨r,hr,hit⟩ := cover n ht
    have diff : r ≠ p := by
      rintro rfl
      exact ne (hit.symm.trans hc)
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨diff,hr⟩,mem_filter.mpr ⟨ht,hc,hit⟩⟩
  exact (not_lt_of_ge ((card_le_card inc).trans (card_biUnion_le.trans
    (sum_le_sum pair)))) large

/-- When a full cover exists, the total loads on forced and unforced
primes bound the size of the exterior survivor set. -/
theorem forced_mass {ι : Type*} (B : Finset ι) (w D : ι → ℝ)
    (C U m t : ℝ) (sep : C < U)
    (cap : ∀ p ∈ B, D p ≤ U*w p)
    (stock : m ≤ ∑ p ∈ B, D p)
    (margin : (t*U+(1-t)*C)*(∑ p ∈ B, w p) < m) :
    t*(∑ p ∈ B, w p) < ∑ p ∈ B.filter (fun p => C*w p < D p), w p := by
  classical
  have bound : (∑ p ∈ B, D p) ≤
      C*(∑ p ∈ B, w p) + (U-C)*(∑ p ∈ B.filter (fun p => C*w p < D p), w p) := by
    rw [mul_sum,mul_sum,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    split_ifs with h
    · linarith only [cap p hp]
    · simpa only [add_zero] using le_of_not_gt h
  by_contra! h
  have small := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr sep.le)
  linarith only [bound,stock,margin,small]

/-- Downward bound for the surviving stock and upward bounds for the
reciprocal sum, one row and a wrong row. Every comparison is rational. -/
def margins (j : Fin 49) : Prop :=
  let a : ℚ := (50 + (j.val : ℚ))/100
  let h : ℚ := 1/100
  let b := a+h
  let θ : ℚ := 499/250
  let k := h/a
  let E := (2/θ)*((θ-2)/(θ-1)+h/b+h/(θ-a))
  let U := 2/(θ-b)+1/10000
  let C := 2*k/(θ-2*b)+1/10000
  let t : ℚ := if j.val < 46 then 3/4 else if j.val < 48 then 2/3 else 2/5
  0 < C ∧ C < U ∧ (t*U+(1-t)*C)*k < E

instance (j : Fin 49) : Decidable (margins j) := by unfold margins; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem grid : ∀ j : Fin 49, margins j := by decide +kernel

end ClassesForcees687
#print axioms ClassesForcees687.force_row
#print axioms ClassesForcees687.forced_mass
#print axioms ClassesForcees687.grid
