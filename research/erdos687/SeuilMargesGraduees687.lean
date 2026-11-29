import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SeuilMargesGraduees687
open Finset

private theorem three (a : ℝ) (ha : 0≤a) :
    let r := a/(a+2)
    2*r+(2/3)*r^3+(2/5)*r^5 ≤ Real.log (1+a) := by
  have h := sum_le_hasSum (range 3) (fun i _ => by positivity)
    (Real.hasSum_log_one_add ha)
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat] at h
  dsimp
  convert h using 1 <;> norm_num <;> ring

theorem budget :
    let l := Real.log (3/2:ℝ)
    (1:ℝ)/1000 < (3/2)*(1-l+l^2/2)*Real.log (1+Real.sqrt 2) - (3/2)*(1-l) := by
  have h := three (1/2) (by norm_num)
  norm_num at h
  have lower : (81:ℝ)/200 ≤ Real.log (3/2:ℝ) := by linarith
  let s := Real.sqrt 2
  have s2 : s^2=2 := Real.sq_sqrt (by norm_num)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have bound : (707:ℝ)/500 ≤ s := by
    by_contra! small
    have low := mul_self_lt_mul_self sp small
    nlinarith only [s2,low]
  have root : (207:ℝ)/500 ≤ s/(s+2) := by
    apply (le_div_iff₀ (by linarith : 0<s+2)).mpr
    nlinarith only [bound]
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤207/500) root 3
  have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤207/500) root 5
  have y : (22:ℝ)/25 ≤ Real.log (1+s) := by
    have upper := three s sp
    dsimp only at upper
    linarith only [root,h3,h5,upper]
  dsimp only
  let l := Real.log (3/2:ℝ)
  have coeff : 0 ≤ (3/2:ℝ)*(1-l+l^2/2) := by nlinarith only [sq_nonneg (l-1)]
  have l2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤81/200) lower 2
  have transfer := mul_le_mul_of_nonneg_left y coeff
  change _ < (3/2:ℝ)*(1-l+l^2/2)*Real.log (1+s) - (3/2)*(1-l)
  change 81/200 ≤ l at lower
  change (81/200:ℝ)^2 ≤ l^2 at l2
  nlinarith only [transfer,lower,l2]

end SeuilMargesGraduees687
#print axioms SeuilMargesGraduees687.budget
