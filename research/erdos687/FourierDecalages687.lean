import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

namespace FourierDecalages687
noncomputable section
open Finset ZMod
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

private theorem transpose (f g : ZMod N → ℂ) :
    (∑ k, (dft f k) * g k) = ∑ n, f n * dft g n := by
  simp only [dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro k _
  rw [mul_comm k n]
  ring

private theorem transform_dual (f : ZMod N → ℂ) (k : ZMod N) :
    dft (fun n => conj (f (-n))) k = conj (dft f k) := by
  simp only [dft_apply, smul_eq_mul, map_sum, map_mul]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun n => by
    simp only [Equiv.neg_apply, neg_mul, neg_neg, ← AddChar.map_neg_eq_conj])

theorem energy (f : ZMod N → ℂ) :
    (∑ k, Complex.normSq (dft f k)) = (N:ℝ) * ∑ n, Complex.normSq (f n) := by
  have eqn := transpose f (dft (fun n => conj (f (-n))))
  rw [dft_dft] at eqn
  simp only [transform_dual, neg_neg, smul_eq_mul] at eqn
  simp_rw [show ∀ z : ℂ, z*((N:ℂ)*conj z)=(N:ℂ)*(z*conj z) by intro z; ring,
    Complex.mul_conj] at eqn
  rw [←mul_sum] at eqn
  exact_mod_cast eqn

def corr (f B : ZMod N → ℂ) (c : ZMod N) := ∑ n, f n * B (n+c)

theorem translate (B : ZMod N → ℂ) (h k : ZMod N) :
    dft (fun c => B (h+c)) k = stdAddChar (h*k) * dft B k := by
  simp only [dft_apply, smul_eq_mul, mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft h) _ _ (fun c => by
    change stdAddChar (-(c*k))*B (h+c) =
      stdAddChar (h*k)*(stdAddChar (-((h+c)*k))*B (h+c))
    rw [←mul_assoc, ← AddChar.map_add_eq_mul]
    rw [show h*k + -((h+c)*k) = -(c*k) by ring])

theorem transform_corr (f B : ZMod N → ℂ) (k : ZMod N) :
    dft (corr f B) k = dft f (-k) * dft B k := by
  conv_lhs =>
    simp only [dft_apply, corr, smul_eq_mul, mul_sum]
    rw [sum_comm]
  conv_rhs => rw [dft_apply f (-k), sum_mul]
  apply sum_congr rfl
  intro n _
  calc
    _ = f n * dft (fun c => B (n+c)) k := by
      simp only [dft_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro c _
      ring
    _ = _ := by rw [translate, mul_neg, neg_neg, smul_eq_mul]; ring

/-- Counting-measure operator bound. Use the difference between the
prime-product indicator and its periodic model as the kernel B. -/
theorem transfer (f B : ZMod N → ℂ) (A : ℝ)
    (cap : ∀ k, Complex.normSq (dft B k) ≤ A) :
    (∑ c, Complex.normSq (corr f B c)) ≤ A*(∑ n, Complex.normSq (f n)) := by
  have rev : (∑ k, Complex.normSq (dft f (-k))) = ∑ k, Complex.normSq (dft f k) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have e : (N:ℝ)*(∑ c, Complex.normSq (corr f B c)) ≤
      (N:ℝ)*(A*∑ n, Complex.normSq (f n)) := calc
    _ = ∑ k, Complex.normSq (dft (corr f B) k) := (energy _).symm
    _ ≤ ∑ k, A*Complex.normSq (dft f (-k)) := by
      apply sum_le_sum
      intro k _
      rw [transform_corr, map_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (cap k) (Complex.normSq_nonneg _)
    _ = _ := by rw [←mul_sum,rev,energy]; ring
  have positive : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact le_of_mul_le_mul_left e positive

end
end FourierDecalages687
#print axioms FourierDecalages687.energy
#print axioms FourierDecalages687.translate
#print axioms FourierDecalages687.transform_corr
#print axioms FourierDecalages687.transfer
