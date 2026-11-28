import Multiplicateurs687
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MomentMultiplicateur687
open Finset Multiplicateurs687
open scoped BigOperators

theorem moment {p : ℝ} (hp : 2 ≤ p) :
    HasSum (fun j : ℕ => (j:ℝ)*mass p j) (p/(p-1)^2) := by
  have pos : 0 < p := by linarith
  have less : ‖p⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    exact (inv_lt_one₀ pos).mpr (by linarith)
  have h := hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 less
  have eq : (fun j : ℕ => (j:ℝ)*mass p j) = fun j : ℕ => (j:ℝ)*p⁻¹^j := by
    funext j
    cases j with
    | zero => simp
    | succ j => rw [divisible_weight]
  rw [eq]
  have denom : 1-p⁻¹=(p-1)/p := by field_simp [pos.ne']
  simp only [Nat.descFactorial_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at h
  convert h using 1
  rw [denom,div_pow,div_div_eq_mul_div,show (1+1:ℕ)=2 by decide]
  rw [show p⁻¹*p^2=p by rw [pow_two,inv_mul_cancel_left₀ pos.ne']]

private theorem coord {ι : Type*} [Fintype ι] (R : Finset (ι → ℕ))
    (p : ι → ℝ) (hp : ∀ i, 2 ≤ p i) (i : ι) :
    (∑ e ∈ R, (e i:ℝ)*∏ k, mass (p k) (e k)) ≤ p i/(p i-1)^2 := by
  classical
  let A := fun k : ι => R.image (fun e => e k)
  let f := fun (k : ι) (j : ℕ) => (if k=i then (j:ℝ) else 1)*mass (p k) j
  have nonneg (k : ι) (j : ℕ) : 0 ≤ f k j := by
    dsimp only [f]
    apply mul_nonneg _ (mass_nonneg (hp k) _)
    split <;> positivity
  have term (e : ι → ℕ) : (∏ k, f k (e k))=(e i:ℝ)*∏ k, mass (p k) (e k) := by
    dsimp only [f]
    rw [Finset.prod_mul_distrib]
    simp
  have sub : R ⊆ Fintype.piFinset A := fun e he =>
    Fintype.mem_piFinset.mpr (fun k => mem_image_of_mem _ he)
  calc
    _ = ∑ e ∈ R, ∏ k, f k (e k) := sum_congr rfl fun e _ => (term e).symm
    _ ≤ ∑ e ∈ Fintype.piFinset A, ∏ k, f k (e k) :=
      sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => prod_nonneg (fun k _ => nonneg k _))
    _ = ∏ k, ∑ j ∈ A k, f k j := (Finset.prod_univ_sum A f).symm
    _ ≤ ∏ k, if k=i then p i/(p i-1)^2 else 1 := by
      apply prod_le_prod₀ (fun k _ => sum_nonneg (fun j _ => nonneg k j))
      intro k _
      by_cases h : k=i
      · subst k
        simpa [f] using sum_le_hasSum (A i)
          (fun j _ => mul_nonneg (Nat.cast_nonneg j) (mass_nonneg (hp i) j)) (moment (hp i))
      · simpa [f,h] using sum_le_hasSum (A k)
          (fun j _ => mass_nonneg (hp k) j) (conservation (hp k))
    _ = _ := by simp

theorem tail {ι : Type*} [Fintype ι] (R : Finset (ι → ℕ)) (p : ι → ℝ)
    (hp : ∀ i, 2 ≤ p i) {T : ℝ}
    (large : ∀ e ∈ R, T ≤ ∑ i, Real.log (p i)*(e i:ℝ)) :
    T*(∑ e ∈ R, ∏ k, mass (p k) (e k)) ≤ ∑ i, Real.log (p i)*(p i/(p i-1)^2) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ R, (∑ i, Real.log (p i)*(e i:ℝ))*(∏ k, mass (p k) (e k)) := by
      apply sum_le_sum
      exact fun e he => mul_le_mul_of_nonneg_right (large e he)
        (prod_nonneg (fun k _ => mass_nonneg (hp k) _))
    _ = ∑ i, Real.log (p i)*(∑ e ∈ R, (e i:ℝ)*∏ k, mass (p k) (e k)) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (coord R p hp i)
      (Real.log_nonneg (by linarith [hp i])))

end MomentMultiplicateur687
#print axioms MomentMultiplicateur687.moment
#print axioms MomentMultiplicateur687.tail
