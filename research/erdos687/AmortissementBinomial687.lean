import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace AmortissementBinomial687
open Finset

def weight (k : ℕ) (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -(j.choose k:ℚ)*t^(j+1)

theorem probability (t : ℚ) (ht : 0≤t) (upper : t≤1) (j k : ℕ) (hk : k≤j) :
    (1-t)^k*t^(j-k)*(j.choose k:ℚ) ≤ 1 := by
  have non : 0≤1-t := by linarith
  have bound := single_le_sum (f:=fun i => (1-t)^i*t^(j-i)*(j.choose i:ℚ))
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← add_pow] at bound
  simpa using bound

theorem tail (t : ℚ) (ht : 0≤t) (upper : t<1) (j k : ℕ) :
    (j.choose k:ℚ)*t^(j+1) ≤ t*(t/(1-t))^k := by
  by_cases hk : k≤j
  · have one : 0<1-t := by linarith
    have h := mul_le_mul_of_nonneg_right (probability t ht upper.le j k hk)
      (pow_nonneg ht (k+1))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos one k)]
    rw [show j+1=(j-k)+(k+1) by omega,pow_add]
    rw [pow_succ t k] at *
    linarith only [h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    have non : 0≤1-t := by linarith
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg ht (pow_nonneg (div_nonneg ht non) k)

theorem point (k : ℕ) (t : ℚ) (ht : 0≤t) (upper : t<1) (j : ℕ) :
    (if j=0 then (1:ℚ) else 0)-t*(t/(1-t))^k ≤ weight k t j ∧
      weight k t j ≤ (if j=0 then (1:ℚ) else 0) := by
  have non : 0≤1-t := by linarith
  cases j with
  | zero =>
    simp only [weight,if_true,le_refl,and_true]
    exact sub_le_self _ (by positivity)
  | succ j =>
    simp only [weight,Nat.succ_ne_zero,if_false,zero_sub]
    have cost := tail t ht upper j k
    have pos := mul_nonneg (Nat.cast_nonneg (α:=ℚ) (j.choose k)) (pow_nonneg ht (j+1))
    constructor <;> linarith

end AmortissementBinomial687
#print axioms AmortissementBinomial687.point
