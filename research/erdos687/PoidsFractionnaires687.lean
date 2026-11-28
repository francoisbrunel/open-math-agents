import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PoidsFractionnaires687
open Finset

/-- An exact mixture eliminates every separating vertex weight, with
one capacity bound shared by the classes of each prime. -/
theorem no_weight {ι α : Type*} (rows : Finset ι) (vertices : Finset α)
    (mass : ι → ℝ) (inc : ι → α → ℝ) (w : α → ℝ) (cap : ι → ℝ)
    {den : ℝ} (pos : 0 < den) (hm : ∀ i ∈ rows, 0 ≤ mass i)
    (hw : ∀ v ∈ vertices, 0 ≤ w v)
    (cover : ∀ v ∈ vertices, den ≤ ∑ i ∈ rows, mass i * inc i v)
    (bound : ∀ i ∈ rows, ∑ v ∈ vertices, w v * inc i v ≤ cap i) :
    (∑ v ∈ vertices, w v) ≤ (∑ i ∈ rows, mass i * cap i) / den := by
  apply (le_div_iff₀ pos).mpr
  calc
    _ = ∑ v ∈ vertices, w v * den := sum_mul ..
    _ ≤ ∑ v ∈ vertices, w v * ∑ i ∈ rows, mass i * inc i v :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (cover v hv) (hw v hv)
    _ = ∑ i ∈ rows, mass i * ∑ v ∈ vertices, w v * inc i v := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      exact sum_congr rfl (fun v hv => by ring)
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound i hi) (hm i hi)

end PoidsFractionnaires687
#print axioms PoidsFractionnaires687.no_weight
