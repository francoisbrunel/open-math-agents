import Mathlib.Tactic

namespace VarianceFibres687
open Finset
open scoped BigOperators

/-- Conditional moment estimate for the number removed by a uniform
residue. The cap costs one power, times the mean number removed. -/
theorem increment {α : Type*} (B : Finset α) (X : α → ℝ)
    {d K t : ℝ} (mean : ∑ b ∈ B, X b = B.card*d)
    (bound : ∀ b ∈ B, 0 ≤ X b ∧ X b ≤ K)
    (dp : 0 ≤ d) (dk : d ≤ K) (small : |t| * K ≤ 1) :
    ∑ b ∈ B, Real.exp (t*(d-X b)) ≤ B.card*Real.exp (t^2*K*d) := by
  have each (b : α) (hb : b ∈ B) : |d-X b| ≤ K := by
    exact abs_le.mpr ⟨by linarith [(bound b hb).2],by linarith [(bound b hb).1]⟩
  have quad : ∑ b ∈ B, X b ^ 2 ≤ K*(B.card*d) := by
    rw [← mean,mul_sum]
    apply sum_le_sum
    intro b hb
    simpa only [sq] using mul_le_mul_of_nonneg_right (bound b hb).2 (bound b hb).1
  have expand (b : α) : 1+t*(d-X b)+(t*(d-X b))^2 =
      (1+t*d+t^2*d^2)+(-t-2*t^2*d)*X b+t^2*X b^2 := by ring
  calc
    _ ≤ ∑ b ∈ B, (1+t*(d-X b)+(t*(d-X b))^2) := by
      apply sum_le_sum
      intro b hb
      have h := Real.abs_exp_sub_one_sub_id_le (x := t*(d-X b))
        (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (each b hb) (abs_nonneg _)).trans small)
      linarith only [(le_abs_self _).trans h]
    _ ≤ B.card*(1+t^2*K*d) := by
      simp_rw [expand]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,mean]
      simp only [sum_const,nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_left quad (sq_nonneg t),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) (sq_nonneg (t*d))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (t^2*K*d)])
      (Nat.cast_nonneg _)

end VarianceFibres687

#print axioms VarianceFibres687.increment
