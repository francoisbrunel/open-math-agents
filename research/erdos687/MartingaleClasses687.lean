import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace MartingaleClasses687
open scoped BigOperators

/-- With predictable survival weights the conditional expectation of
the remaining mass agrees with the mass before the next row is drawn. -/
theorem step {α β : Type*} (R : Finset α) (S : Finset β)
    (μ : α → ℝ) (w : β → ℝ) (hit : α → β → Prop) [DecidableRel hit]
    (prob : ∑ r ∈ R, μ r = 1) :
    (∑ r ∈ R, μ r*(∑ v ∈ S, if hit r v then 0 else w v)) =
      ∑ v ∈ S, w v*(1-(∑ r ∈ R, if hit r v then μ r else 0)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have splitMass :
      (∑ r ∈ R, if hit r v then 0 else μ r) +
      (∑ r ∈ R, if hit r v then μ r else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← prob]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : hit r v <;> simp [h]
  calc
    _ = w v*(∑ r ∈ R, if hit r v then 0 else μ r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : hit r v <;> simp [h,mul_comm]
    _ = _ := by rw [show (∑ r ∈ R, if hit r v then 0 else μ r) =
      1-(∑ r ∈ R, if hit r v then μ r else 0) by linarith]

/-- The absolute increment is bounded by one maximum fiber weight. -/
theorem increment {α : Type*} (R : Finset α) (μ charge : α → ℝ)
    {F : ℝ} (prob : ∑ r ∈ R, μ r = 1) (pos : ∀ r ∈ R, 0 ≤ μ r)
    (cap : ∀ r ∈ R, 0 ≤ charge r ∧ charge r ≤ F) {i} (hi : i ∈ R) :
    |(∑ r ∈ R, μ r*charge r)-charge i| ≤ F := by
  have lower : 0 ≤ ∑ r ∈ R, μ r*charge r :=
    Finset.sum_nonneg fun r hr => mul_nonneg (pos r hr) (cap r hr).1
  have upper : (∑ r ∈ R, μ r*charge r) ≤ F := calc
    _ ≤ ∑ r ∈ R, μ r*F :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (cap r hr).2 (pos r hr)
    _ = _ := by rw [← Finset.sum_mul, prob, one_mul]
  exact abs_le.mpr ⟨by linarith [(cap i hi).2], by linarith [(cap i hi).1]⟩

end MartingaleClasses687

#print axioms MartingaleClasses687.step
#print axioms MartingaleClasses687.increment
