import Mathlib.Tactic

namespace EcartAminci687
open Finset

private theorem expand (P : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) :
    (∏ p ∈ P, (1+c*w p)) = ∑ T ∈ P.powerset, c^T.card * ∏ p ∈ T, w p := by
  rw [prod_one_add]
  simp [prod_mul_distrib]

/-- Exact discrepancy of a thinned residue profile in any finite stock. -/
theorem discrepancy (S P : Finset ℕ) (a : ℕ → ℕ) (t : ℝ) :
    (∑ n ∈ S, t^(P.filter fun p => n%p=a p%p).card) -
      (S.card : ℝ)*(∏ p ∈ P, (1+(t-1)*(p : ℝ)⁻¹)) =
      ∑ T ∈ P.powerset, (t-1)^T.card *
        ((∑ n ∈ S, ∏ p ∈ T, (if n%p=a p%p then (1:ℝ) else 0)) -
          S.card*(∏ p ∈ T, (p : ℝ)⁻¹)) := by
  have term (n : ℕ) : t^(P.filter fun p => n%p=a p%p).card =
      ∏ p ∈ P, (1+(t-1)*(if n%p=a p%p then (1:ℝ) else 0)) := by
    rw [← prod_const (b := t) (s := P.filter fun p => n%p=a p%p),prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases e : n%p=a p%p <;> simp [e]
  simp_rw [term,expand]
  rw [sum_comm (s := S),mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [← mul_sum]
  ring

/-- A uniform bound for the cost of discarding a collection of subset
discrepancies, each of absolute value at most one. -/
theorem discard (small : Finset (Finset ℕ)) (e : Finset ℕ → ℝ) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (bound : ∀ T ∈ small, |e T| ≤ 1) :
    |∑ T ∈ small, (t-1)^T.card*e T| ≤ small.card := by
  calc
    _ ≤ ∑ T ∈ small, |(t-1)^T.card*e T| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _T ∈ small, (1 : ℝ) := sum_le_sum fun T hT => by
      rw [abs_mul,abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩))
        (bound T hT) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = _ := by simp

end EcartAminci687
#print axioms EcartAminci687.discrepancy
#print axioms EcartAminci687.discard
