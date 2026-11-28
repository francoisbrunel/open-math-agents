import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace CoutPaquets687
open scoped BigOperators

/-- Total chance of winning the race, summed over equally weighted
worlds where this packet survives, with a lower bound in terms
of its survival count and total closed-neighborhood rate. -/
theorem single {ι : Type*} (A : Finset ι) (D : ι → ℝ) {v : ℝ}
    (positive : ∀ i ∈ A, 0 < D i) (speed : 0 ≤ v) :
    v*(A.card:ℝ)^2/(∑ i ∈ A, D i) ≤ ∑ i ∈ A, v/D i := by
  have h := Finset.sq_sum_div_le_sum_sq_div A (fun _ => (1:ℝ)) positive
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_pow] at h
  simpa only [mul_div_assoc, Finset.mul_sum, mul_one_div] using
    mul_le_mul_of_nonneg_left h speed

/-- Sum the packet inequalities, retaining the exact set of worlds
in which each packet survives. -/
theorem weighted {ι ε : Type*} [DecidableEq ι] (Ω : Finset ι) (E : Finset ε)
    (A : ε → Finset ι) (D : ε → ι → ℝ) (v : ε → ℝ)
    (support : ∀ e ∈ E, A e ⊆ Ω)
    (positive : ∀ e ∈ E, ∀ i ∈ A e, 0 < D e i)
    (speed : ∀ e ∈ E, 0 ≤ v e) :
    (∑ e ∈ E, v e*((A e).card:ℝ)^2/(∑ i ∈ A e, D e i)) ≤
      ∑ i ∈ Ω, ∑ e ∈ E, if i ∈ A e then v e/D e i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have eqn : Ω.filter (fun i => i ∈ A e) = A e := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨support e he h,h⟩⟩
  rw [← Finset.sum_filter,eqn]
  exact single (A e) (D e) (positive e he) (speed e he)

end CoutPaquets687

#print axioms CoutPaquets687.weighted
