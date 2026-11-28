import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordered logarithmic divisor selections in rough smooth-number counts. -/
namespace DiviseursOrdonnes687
open Finset
variable {ι : Type*} [DecidableEq ι]

noncomputable def ordered (w : ι → ℝ) : ℕ → Finset ι → ℝ
  | 0,_ => 1
  | k+1,S => ∑ p ∈ S, w p * ordered w k (S.erase p)

theorem lower (w : ι → ℝ) (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (k : ℕ) (S : Finset ι) (bounds : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ M)
    (mass : a+(k:ℝ)*M ≤ ∑ p ∈ S, w p) :
    a^k ≤ ordered w k S := by
  induction k generalizing S with
  | zero => simp [ordered]
  | succ k ih =>
    have enough : a ≤ ∑ p ∈ S, w p := by
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hM)).trans mass
    calc
      a^(k+1) = a*a^k := pow_succ' _ _
      _ ≤ (∑ p ∈ S, w p)*a^k := mul_le_mul_of_nonneg_right enough (pow_nonneg ha _)
      _ = ∑ p ∈ S, w p*a^k := Finset.sum_mul ..
      _ ≤ ordered w (k+1) S := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (bounds p hp).1
        apply ih (S.erase p) (fun q hq => bounds q (Finset.mem_of_mem_erase hq))
        have decomp := Finset.sum_erase_add S w hp
        simp only [Nat.cast_succ,add_mul,one_mul] at mass
        linarith only [mass,decomp,(bounds p hp).2]

end DiviseursOrdonnes687
#print axioms DiviseursOrdonnes687.lower
