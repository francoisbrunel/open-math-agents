import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace LogarithmePrive687

theorem lower : (2:ℝ)/13 ≤ Real.log (7/6:ℝ) := by
  have h := le_hasSum (Real.hasSum_log_one_add (a:=(1/6:ℝ)) (by norm_num)) 0
    (fun j _ => by positivity)
  norm_num at h ⊢
  exact h

/-- The logarithmic integrand in the sixth-level sieve correction is
bounded by the rational function used on the exact quadrature grid. -/
theorem upper (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :
    Real.log (1+t)/(2+t) ≤ 2*t/(2+t)^2+(8/9)*t^3/(2+t)^4 := by
  let r := t/(t+2)
  have rp : 0 ≤ r := div_nonneg lo (by linarith)
  have rh : r ≤ 1/2 := (div_le_iff₀ (by linarith : 0<t+2)).mpr (by linarith)
  let f (k : ℕ) : ℝ := 2*(1/(2*(k:ℝ)+1))*r^(2*k+1)
  have hs : HasSum f (Real.log (1+t)) := Real.hasSum_log_one_add lo
  have ht := (hasSum_nat_add_iff' (f:=f) 1).mpr hs
  have geo := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left ((2/3)*r^3)
  have term (n : ℕ) : f (n+1) ≤ ((2/3)*r^3)*(1/4)^n := by
    have coeff : 2*(1/(2*((n+1:ℕ):ℝ)+1)) ≤ 2/3 := by
      push_cast
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      have := Nat.cast_nonneg (α:=ℝ) n
      linarith
    have sq := mul_self_le_mul_self rp rh
    have pow : (r^2)^n ≤ (1/4:ℝ)^n := pow_le_pow_left₀ (sq_nonneg r) (by nlinarith only [sq]) _
    have poweq : r^(2*(n+1)+1) = r^3*(r^2)^n := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> omega
    unfold f
    rw [poweq,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right coeff (pow_nonneg rp _)) pow
      (pow_nonneg (sq_nonneg r) _) (by positivity)
  have bound := hasSum_le term ht geo
  simp only [Finset.sum_range_one,f,Nat.cast_zero,mul_zero,zero_add,div_one,mul_one,pow_one] at bound
  have alg : (2*r+(8/9)*r^3)/(2+t)=2*t/(2+t)^2+(8/9)*t^3/(2+t)^4 := by
    dsimp only [r]
    rw [add_comm t 2]
    field_simp
    <;> ring
  rw [←alg]
  apply div_le_div_of_nonneg_right _ (by linarith)
  norm_num at bound
  linarith only [bound]

end LogarithmePrive687
#print axioms LogarithmePrive687.lower
#print axioms LogarithmePrive687.upper
