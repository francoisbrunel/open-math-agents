import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace VoisinsMasque687
open Finset

theorem distinct_residues {p : ℝ} (hp : 2 < p) :
    (p-3)/(p-1) ≤ ((p-2)/(p-1))^2 := by
  have h : 0 < p-1 := by linarith
  rw [div_pow, div_le_div_iff₀ h (sq_pos_of_pos h)]
  nlinarith [sq_nonneg (p-1)]

theorem equal_residues {p : ℝ} (hp : 2 < p) :
    (p-2)/(p-1) = (1+1/(p-2))*((p-2)/(p-1))^2 := by
  have h1 : p-1 ≠ 0 := by linarith
  have h2 : p-2 ≠ 0 := by linarith
  field_simp [h1,h2]
  <;> ring

/-- In the conditional CRT space X counts uncovered neighbors. A pair
bound controls the total probability of seeing at most half the mean. -/
theorem lower_tail {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    {μ η : ℝ} (hm : 0 ≤ μ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (unit : ∑ i ∈ S, w i = 1) (mean : ∑ i ∈ S, w i*X i = μ)
    (pairs : ∑ i ∈ S, w i*(X i^2-X i) ≤ (1+η)*μ^2) :
    μ^2 * (∑ i ∈ S.filter (fun i => X i ≤ μ/2), w i) ≤ 4*(μ+η*μ^2) := by
  have var : (∑ i ∈ S, w i*(X i-μ)^2) ≤ μ+η*μ^2 := calc
    _ = (∑ i ∈ S, w i*(X i^2-X i)) + (1-2*μ)*(∑ i ∈ S, w i*X i)
        + μ^2*(∑ i ∈ S, w i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by rw [mean, unit]; linarith
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ S.filter (fun i => X i ≤ μ/2), 4*(w i*(X i-μ)^2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hs,hx⟩ := mem_filter.mp hi
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ μ/2)
        (by linarith : μ/2 ≤ μ-X i) 2
      nlinarith [mul_nonneg (hw i hs) (sub_nonneg.mpr sq)]
    _ ≤ ∑ i ∈ S, 4*(w i*(X i-μ)^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i hi _ => by exact mul_nonneg (by norm_num) (mul_nonneg (hw i hi) (sq_nonneg _)))
    _ ≤ _ := by rw [← mul_sum]; linarith

end VoisinsMasque687
#print axioms VoisinsMasque687.distinct_residues
#print axioms VoisinsMasque687.equal_residues
#print axioms VoisinsMasque687.lower_tail
