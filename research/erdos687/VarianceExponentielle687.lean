import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VarianceExponentielle687
open Finset
open scoped BigOperators

theorem quadratic_envelope {u U : ℝ} (hu : |u| ≤ U) :
    Real.exp u ≤ 1 + u + 2 * Real.exp U * u^2 := by
  have hp : 1 ≤ Real.exp U := Real.one_le_exp (le_trans (abs_nonneg _) hu)
  by_cases small : |u| ≤ 1
  · have h := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le small)
    nlinarith only [h,sq_nonneg u,mul_le_mul_of_nonneg_right hp (sq_nonneg u)]
  · have hu1 : 1 ≤ u^2 := by
      have p := le_of_lt (lt_of_not_ge small)
      simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) p 2
    have absle : |u| ≤ u^2 := by
      have h := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge small)) (abs_nonneg u)
      simpa [← sq,sq_abs] using h
    have exp_le := Real.exp_le_exp.mpr ((le_abs_self u).trans hu)
    have h1 := mul_le_mul_of_nonneg_left hu1 (Real.exp_pos U).le
    have h2 := mul_le_mul_of_nonneg_right hp (sq_nonneg u)
    nlinarith only [exp_le,h1,h2,absle,neg_le_abs u]

/-- Exponential-moment bound for one finite, mean-zero row increment.
The variance may depend on all previously revealed rows. -/
theorem centered_row {α : Type*} (s : Finset α) (X : α → ℝ)
    (K t : ℝ) (ht : 0 ≤ t) (mean : ∑ i ∈ s, X i = 0)
    (cap : ∀ i ∈ s, |X i| ≤ K) :
    ∑ i ∈ s, Real.exp (t*X i) ≤
      (s.card:ℝ) + (2*Real.exp (t*K)*t^2) * ∑ i ∈ s, (X i)^2 := by
  calc
    _ ≤ ∑ i ∈ s, (1 + t*X i + (2*Real.exp (t*K)*t^2)*(X i)^2) := by
      apply sum_le_sum
      intro i hi
      have h : |t*X i| ≤ t*K := by
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (cap i hi) ht
      convert quadratic_envelope h using 1 <;> ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, mean, mul_zero, add_zero,
        sum_const, nsmul_eq_mul, mul_one]

end VarianceExponentielle687
#print axioms VarianceExponentielle687.centered_row
