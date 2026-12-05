import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace BurgessSondes687
open Finset

/-- Orthogonality counts ordered pairs in each occupied residue.
The maximum occupancy bounds this second moment. -/
theorem collisions {ι : Type*} (S : Finset ι) (count : ι → ℕ) {J : ℕ}
    (cap : ∀ i ∈ S, count i ≤ J) :
    (∑ i ∈ S, (count i)^2) ≤ J * ∑ i ∈ S, count i := by
  rw [mul_sum]
  exact sum_le_sum (fun i hi => by rw [pow_two]; exact Nat.mul_le_mul_right _ (cap i hi))

/-- After taking absolute values, retain cancellation in the interval
character sum while applying Cauchy-Schwarz to the prime factors. -/
theorem nonprincipal {ι : Type*} (S : Finset ι) (a b w : ι → ℝ) (cap : ℝ)
    (apos : ∀ i ∈ S, 0 ≤ a i) (bpos : ∀ i ∈ S, 0 ≤ b i)
    (wpos : ∀ i ∈ S, 0 ≤ w i) (upper : ∀ i ∈ S, w i ≤ cap) :
    (∑ i ∈ S, w i*(a i*b i))^2 ≤
      cap^2*((∑ i ∈ S, (a i)^2)*(∑ i ∈ S, (b i)^2)) := by
  have h : (∑ i ∈ S, w i*(a i*b i)) ≤ cap*∑ i ∈ S, a i*b i := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (upper i hi) (mul_nonneg (apos i hi) (bpos i hi)))
  have z : 0 ≤ ∑ i ∈ S, w i*(a i*b i) :=
    sum_nonneg (fun i hi => mul_nonneg (wpos i hi) (mul_nonneg (apos i hi) (bpos i hi)))
  have square := pow_le_pow_left₀ z h 2
  rw [mul_pow] at square
  exact square.trans (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S a b) (sq_nonneg _))

theorem short_window_margin :
    (1:ℚ)/1000 < (8/25:ℚ)/7 - (1001/1000:ℚ)*(8/196) - (1001/1000-499/500) ∧
      (2:ℚ)*(2001/4000) < 1001/1000 := by norm_num

theorem longer_window_margin :
    (1:ℚ)/200 < (49/100:ℚ)/2 - (104/100:ℚ)*(3/16) - (104/100-499/500) ∧
      (2:ℚ)*(519/1000) < 104/100 := by norm_num

/-- Lower linear sieve on the full sequence minus the uniform upper
row budget on the tail. Log(539/501) ≥ 38/539 and log(400/399) ≤ 1/399. -/
theorem middle_band_margin :
    (2:ℚ)/(398/10000) < 51 ∧
      (1:ℚ)/200 < (2/(104/100))*(38/539) - 51/399 := by norm_num

end BurgessSondes687
#print axioms BurgessSondes687.collisions
#print axioms BurgessSondes687.nonprincipal
#print axioms BurgessSondes687.short_window_margin
#print axioms BurgessSondes687.longer_window_margin
#print axioms BurgessSondes687.middle_band_margin
