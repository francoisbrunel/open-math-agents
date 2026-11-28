import Resolvante687

/-! The odd-profile correction is determined by the coefficient of S²
in the cubic integral resolvent. -/
namespace PariteResolvante687
open Set MeasureTheory
open Resolvante687

noncomputable def A (h : ℝ) : ℝ :=
  (1-Real.log h-(Real.log h)^2)/4 + h*(-1/4+Real.log h/2-(Real.log h)^2/8)

noncomputable def primitive (h : ℝ) : ℝ :=
  h*(Real.log h-(Real.log h)^2)/4 + h^2*(-9/32+5*Real.log h/16-(Real.log h)^2/16)

theorem difference (S h : ℝ) :
    (Resolvante687.resolvent (S+4) h - 2*Resolvante687.resolvent (S+2) h
      + Resolvante687.resolvent S h)/2 = 4*A h := by
  unfold Resolvante687.resolvent A
  ring

theorem deriv {h : ℝ} (hp : 0 < h) : HasDerivAt primitive (A h) h := by
  have l := Real.hasDerivAt_log hp.ne'
  have ls := l.pow 2
  have p := (((hasDerivAt_id' h).mul (l.sub ls)).div_const 4).add
    (((hasDerivAt_id' h).pow 2).mul (((hasDerivAt_const h (-(9:ℝ)/32)).add
       ((l.const_mul 5).div_const 16)).sub (ls.div_const 16)))
  convert! p using 1 <;> (try funext t) <;> simp [primitive,A] <;>
    field_simp [hp.ne'] <;> ring

theorem corrected : Resolvante687.resolvent 0 2 - 2*(∫ h : ℝ in 1..2, A h) = 49/72 := by
  have pos {h : ℝ} (hh : h ∈ uIcc (1:ℝ) 2) : 0 < h := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hh
    exact zero_lt_one.trans_le hh.1
  have c : ContinuousOn A (uIcc (1:ℝ) 2) := by
    intro h hh
    have hn := (pos hh).ne'
    apply ContinuousAt.continuousWithinAt
    unfold A
    fun_prop (disch := first | exact hn | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h hh => deriv (pos hh))
    c.intervalIntegrable, endpoint]
  unfold primitive
  rw [Real.log_one]
  ring

end PariteResolvante687
#print axioms PariteResolvante687.difference
#print axioms PariteResolvante687.corrected
