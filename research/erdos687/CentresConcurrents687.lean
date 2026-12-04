import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CentresConcurrents687
open Finset

noncomputable def kept (Q : Finset ℕ) (v : ℕ → ℝ) (owner : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∏ q ∈ Q, if i = owner q then 1 else v q

/-- At any auxiliary prime only one candidate center may avoid the
local loss. This controls their combined density for every prefix. -/
theorem sum_kept (C Q : Finset ℕ) (v : ℕ → ℝ) (owner : ℕ → ℕ)
    (hv : ∀ q ∈ Q, 0 ≤ v q ∧ v q ≤ 1) :
    ∑ i ∈ C, kept Q v owner i ≤ 1 + ((C.card : ℝ)-1) * ∏ q ∈ Q, v q := by
  induction Q using Finset.induction_on with
  | empty => simp [kept]
  | @insert q Q fresh ih =>
    have old := ih (fun r hr => hv r (mem_insert_of_mem hr))
    obtain ⟨pos,top⟩ := hv q (mem_insert_self ..)
    have bound (i : ℕ) : kept Q v owner i ≤ 1 := by
      apply prod_le_one₀
      · intro r hr
        split <;> first | exact zero_le_one | exact (hv r (mem_insert_of_mem hr)).1
      · intro r hr
        split <;> first | exact le_rfl | exact (hv r (mem_insert_of_mem hr)).2
    have splitRow (i : ℕ) : kept (insert q Q) v owner i =
        v q * kept Q v owner i +
        (if i = owner q then (1-v q)*kept Q v owner (owner q) else 0) := by
      unfold kept
      rw [prod_insert fresh]
      by_cases eqn : i = owner q
      · subst i
        simp only [ite_true,one_mul]
        ring
      · simp [eqn]
    rw [sum_congr rfl (fun i _ => splitRow i), sum_add_distrib, ← mul_sum,
      sum_ite_eq', prod_insert fresh]
    have extra : (if owner q ∈ C then (1-v q)*kept Q v owner (owner q) else 0) ≤ 1-v q := by
      split
      · simpa using mul_le_mul_of_nonneg_left (bound (owner q)) (sub_nonneg.mpr top)
      · exact sub_nonneg.mpr top
    linarith only [add_le_add (mul_le_mul_of_nonneg_left old pos) extra]

end CentresConcurrents687
#print axioms CentresConcurrents687.sum_kept
