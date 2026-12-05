import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import BoitesQuatre687

namespace LogBoites687

/-- The rational logarithm minorant used on each selected mesh cell. -/
theorem rational_log {r : ℝ} (hr : 1 ≤ r) :
    2 * ((r-1)/(r+1)) ≤ Real.log r := by
  have pos : 0 < r+1 := by linarith
  let t := (r-1)/(r+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) pos.le
  have small : t < 1 := (div_lt_one pos).mpr (by linarith)
  have identity : (1+t)/(1-t) = r := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    dsimp [t]
    field_simp [pos.ne']
    <;> ring
  have series := Real.sum_range_le_log_div ht small 1
  rw [identity] at series
  simp at series
  change 2*t ≤ Real.log r
  linarith

/-- Endpoints bound the full integrand on the rectangle, not just
at a quadrature point. B is 2-u-z in the application. -/
theorem rectangle {u₀ u u₁ z z₁ B₀ B B₁ l h : ℝ}
    (pu : 0 < u₀) (lu : u₀ ≤ u) (uu : u ≤ u₁)
    (pz : 0 < z) (uz : z ≤ z₁) (pl : 0 < l)
    (lh : l < h) (hb : h < B₀) (lb : B₀ ≤ B) (ub : B ≤ B₁)
    (smallu : u < B)
    (usable : 1 ≤ h*(B₀-l)*u₀/(l*(B₁-h)*(B₁-u₀))) :
    let r := h*(B₀-l)*u₀/(l*(B₁-h)*(B₁-u₀))
    let R := h*(B-l)*u/(l*(B-h)*(B-u))
    2*((r-1)/(r+1))/(u₁*z₁*B₁) ≤ Real.log R/(u*z*B) := by
  dsimp only
  have ph : 0 < h := pl.trans lh
  have bh : 0 < B-h := by linarith
  have bu : 0 < B-u := by linarith
  have d0 : 0 < l*(B₁-h)*(B₁-u₀) := by
    have a : 0 < B₁-h := by linarith
    have b : 0 < B₁-u₀ := by linarith
    positivity
  have den : 0 < l*(B-h)*(B-u) := by positivity
  have num : h*(B₀-l)*u₀ ≤ h*(B-l)*u := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right lb l) ph.le)
      lu pu.le (mul_nonneg ph.le (by linarith))
  have denom : l*(B-h)*(B-u) ≤ l*(B₁-h)*(B₁-u₀) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right ub h) pl.le)
      (by linarith) bu.le (mul_nonneg pl.le (by linarith))
  have rp : h*(B₀-l)*u₀/(l*(B₁-h)*(B₁-u₀)) ≤ h*(B-l)*u/(l*(B-h)*(B-u)) := by
    apply ((div_le_div_iff_of_pos_right d0).mpr num).trans
    apply div_le_div_of_nonneg_left _ den denom
    exact mul_nonneg (mul_nonneg ph.le (by linarith)) (pu.le.trans lu)
  have value := (rational_log usable).trans (Real.log_le_log (by linarith) rp)
  have weight : 0 < u*z*B := mul_pos (mul_pos (pu.trans_le lu) pz) (by linarith)
  have order : u*z*B ≤ u₁*z₁*B₁ := by
    have p1 : 0 ≤ u₁ := ((pu.trans_le lu).trans_le uu).le
    have p2 : 0 ≤ z₁ := (pz.trans_le uz).le
    exact mul_le_mul (mul_le_mul uu uz pz.le p1) ub (by linarith) (mul_nonneg p1 p2)
  exact ((div_le_div_iff_of_pos_right (weight.trans_le order)).mpr value).trans
    (div_le_div_of_nonneg_left (Real.log_nonneg (usable.trans rp)) weight order)

/-- The kernel-evaluated grid beats the analytic deficit for theta=499/250. -/
theorem strict_log_budget :
    Real.log ((250:ℝ)/249) < (BoitesQuatre687.total:ℝ)/10^11 := by
  calc
    _ ≤ (250:ℝ)/249-1 := Real.log_le_sub_one_of_pos (by norm_num)
    _ < _ := by rw [BoitesQuatre687.integer_sum]; norm_num

end LogBoites687
#print axioms LogBoites687.rational_log
#print axioms LogBoites687.rectangle
#print axioms LogBoites687.strict_log_budget
