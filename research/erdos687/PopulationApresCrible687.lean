import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-! Exponential-moment control from the simultaneous survival
probabilities of subsets of one arithmetic progression. -/
namespace PopulationApresCrible687
open Finset

private theorem sum_subsets {V : Type*} (E : Finset V) (v : ℝ) :
    (∑ S ∈ E.powerset, v^S.card)=(1+v)^E.card := by
  simpa only [one_pow,mul_one,add_comm v 1] using sum_pow_mul_eq_add_pow v 1 E

theorem generating {V Ω : Type*} [DecidableEq V]
    (E : Finset V) (samples : Finset Ω) (mass : Ω → ℝ) (survives : Ω → Finset V)
    (subset : ∀ ω ∈ samples, survives ω ⊆ E) {A v : ℝ} (hv : 0 ≤ v)
    (joint : ∀ S ∈ E.powerset,
      (∑ ω ∈ samples, if S ⊆ survives ω then mass ω else 0) ≤ A^S.card) :
    (∑ ω ∈ samples, mass ω*(1+v)^(survives ω).card) ≤ (1+A*v)^E.card := by
  classical
  have per (ω : Ω) (hω : ω ∈ samples) :
      mass ω*(1+v)^(survives ω).card =
      ∑ S ∈ E.powerset, (if S ⊆ survives ω then mass ω else 0)*v^S.card := by
    have filt : E.powerset.filter (fun S => S ⊆ survives ω)=(survives ω).powerset := by
      ext S
      simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact fun h => h.trans (subset ω hω)
    rw [← sum_subsets,Finset.mul_sum, ← filt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    split <;> simp_all
  calc
    _ = ∑ S ∈ E.powerset, ∑ ω ∈ samples,
          (if S ⊆ survives ω then mass ω else 0)*v^S.card :=
      (Finset.sum_congr rfl per).trans Finset.sum_comm
    _ ≤ ∑ S ∈ E.powerset, A^S.card*v^S.card := by
      apply Finset.sum_le_sum
      intro S hs
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (joint S hs) (pow_nonneg hv _)
    _ = _ := by simpa only [mul_pow] using sum_subsets E (A*v)

end PopulationApresCrible687
#print axioms PopulationApresCrible687.generating
