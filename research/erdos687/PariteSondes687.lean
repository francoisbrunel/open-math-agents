import FourierDecalages687
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

namespace PariteSondes687
noncomputable section
open Finset ZMod FourierDecalages687
variable {N : ℕ} [NeZero N]

/-- Fourier uniformity of the signed divisor sequence controls its
correlation with translations of any test set. -/
theorem divisor_energy (f B : ZMod N → ℂ) (A : ℝ)
    (cap : ∀ k, Complex.normSq (dft f k) ≤ A) :
    (∑ c, Complex.normSq (corr f B c)) ≤ A*(∑ n, Complex.normSq (B n)) := by
  have h : (N:ℝ)*(∑ c, Complex.normSq (corr f B c)) ≤
      (N:ℝ)*(A*∑ n, Complex.normSq (B n)) := calc
    _ = ∑ k, Complex.normSq (dft (corr f B) k) := (energy _).symm
    _ ≤ ∑ k, A*Complex.normSq (dft B k) := by
      apply sum_le_sum
      intro k _
      rw [transform_corr, map_mul]
      exact mul_le_mul_of_nonneg_right (cap (-k)) (Complex.normSq_nonneg _)
    _ = _ := by rw [←mul_sum,energy]; ring
  exact le_of_mul_le_mul_left h (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

/-- Aggregate signed errors absolutely before declaring shifts exceptional.
The same good shifts then work for all bounded choices of divisor weights. -/
theorem bad_shifts {ι κ : Type*} (C T : Finset ι) (D : Finset κ)
    (e : ι → κ → ℝ) (cap : κ → ℝ) (t : ℝ) (sub : T ⊆ C)
    (pos : ∀ d ∈ D, 0 ≤ cap d)
    (energyBound : ∀ d ∈ D, C.card * (∑ c ∈ C, (e c d)^2) ≤ (cap d)^2)
    (bad : ∀ c ∈ T, t ≤ ∑ d ∈ D, |e c d|) :
    (T.card : ℝ)*t ≤ ∑ d ∈ D, cap d := by
  have one (d : κ) (hd : d ∈ D) : (∑ c ∈ C, |e c d|) ≤ cap d := by
    have h := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => |e c d|)
    simp only [sq_abs] at h
    nlinarith [energyBound d hd,pos d hd]
  calc
    _ = ∑ _c ∈ T, t := by simp
    _ ≤ ∑ c ∈ T, ∑ d ∈ D, |e c d| := sum_le_sum bad
    _ ≤ ∑ c ∈ C, ∑ d ∈ D, |e c d| :=
      sum_le_sum_of_subset_of_nonneg sub (fun c _ _ => sum_nonneg (fun d _ => abs_nonneg _))
    _ = ∑ d ∈ D, ∑ c ∈ C, |e c d| := sum_comm
    _ ≤ _ := sum_le_sum one

end
end PariteSondes687
#print axioms PariteSondes687.divisor_energy
#print axioms PariteSondes687.bad_shifts
