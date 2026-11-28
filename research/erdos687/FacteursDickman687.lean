import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace FacteursDickman687
open PowerSeries
open scoped PowerSeries BigOperators

private noncomputable def weight (j m : ℕ) : ℝ :=
  (1/((j:ℝ)+1))^m/(m.factorial:ℝ)

noncomputable def factor (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun k => if j+1 ∣ k then weight j (k/(j+1)) else 0)

theorem at_multiple (j m : ℕ) :
    coeff ((j+1)*m) (factor j) = weight j m := by
  simp [factor,Nat.mul_div_cancel_left _ (Nat.succ_pos j)]

theorem off_multiple {j k : ℕ} (h : ¬ j+1 ∣ k) : coeff k (factor j) = 0 := by simp [factor,h]

theorem factor_zero (j : ℕ) : coeff 0 (factor j) = 1 := by simp [factor,weight]

theorem mass (j : ℕ) :
    HasSum (fun k => coeff k (factor j)) (Real.exp (1/((j:ℝ)+1))) := by
  have inj : Function.Injective (fun m : ℕ => (j+1)*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h
  apply (inj.hasSum_iff (fun k hk => off_multiple (fun ⟨m,hm⟩ => hk ⟨m,hm.symm⟩))).mp
  change HasSum (fun m : ℕ => coeff ((j+1)*m) (factor j)) _
  simpa only [Function.comp_apply,at_multiple,weight,Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_div_hasSum_exp (1/((j:ℝ)+1))

theorem deriv (j : ℕ) :
    PowerSeries.derivative (factor j) = X^j * factor j := by
  ext k
  rw [coeff_derivative,coeff_X_pow_mul']
  by_cases h : j+1 ∣ k+1
  · obtain ⟨m,hm⟩ := h
    cases m with
    | zero => simp at hm
    | succ m =>
      have hg : j ≤ k := by rw [Nat.mul_succ] at hm; omega
      have sub : k-j=(j+1)*m := by rw [Nat.mul_succ] at hm; omega
      rw [if_pos hg,hm,sub,at_multiple,at_multiple]
      have realEq : (k:ℝ)+1 = ((j:ℝ)+1)*((m:ℝ)+1) := by exact_mod_cast hm
      rw [realEq]
      simp only [weight,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
      <;> ring
  · rw [off_multiple h,zero_mul]
    split_ifs with hk
    · apply Eq.symm
      apply off_multiple
      rintro ⟨m,hm⟩
      apply h
      refine ⟨m+1,?_⟩
      rw [Nat.mul_succ]
      omega
    · rfl

end FacteursDickman687

#print axioms FacteursDickman687.mass
#print axioms FacteursDickman687.deriv
