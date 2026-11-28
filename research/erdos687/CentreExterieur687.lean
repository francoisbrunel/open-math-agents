import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace CentreExterieur687

theorem interval_slack {v t : ℝ} (hv : v ≤ 27/20) (ht : t ≤ 27/50) :
    (17/30)*(v-t) + 1/1000 ≤ 1-t := by linarith

theorem margin :
    2*Real.log (3/2) + 1/100 <
      min (5/6) (20/27 + (20/17)*Real.log (27/25)) := by
  have expBound := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 51/125) 4
  have logUpper : Real.log (3/2) < 51/125 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ expBound
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have reciprocal := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25/27)
  rw [show (25/27:ℝ)=(27/25)⁻¹ by norm_num, Real.log_inv] at reciprocal
  exact lt_min (by linarith) (by linarith)

end CentreExterieur687

#print axioms CentreExterieur687.interval_slack
#print axioms CentreExterieur687.margin
