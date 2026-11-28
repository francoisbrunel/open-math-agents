import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace DeuxRegimes687

/-- At the split H^(499/2000) the linear lower sieve has s>2,
and the prime witness budget at the endpoint H^(43/80) is positive. -/
theorem split_margin :
    (2:ℝ) < (1/2)/(499/2000) ∧
    Real.log ((1/2:ℝ)/(499/2000)) +
      2 * Real.log ((43/80:ℝ)/(1-43/80)) < 1 := by
  constructor
  · norm_num
  · let a : ℝ := (1/2)/(499/2000)
    let b : ℝ := (43/80)/(1-43/80)
    change Real.log a + 2 * Real.log b < 1
    have ha : a ≠ 0 := by norm_num [a]
    have hb : b ≠ 0 := by norm_num [b]
    have h : a*b^2 < Real.exp 1 :=
      lt_trans (by norm_num [a,b]) Real.exp_one_gt_d9
    have eqn : Real.log (a*b^2) = Real.log a + 2*Real.log b := by
      rw [Real.log_mul ha (pow_ne_zero _ hb), Real.log_pow]
      norm_num
    rw [← eqn]
    exact (Real.log_lt_iff_lt_exp (by norm_num [a,b])).mpr h

end DeuxRegimes687
#print axioms DeuxRegimes687.split_margin
