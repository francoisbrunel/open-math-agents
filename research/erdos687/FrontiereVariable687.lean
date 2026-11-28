import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic of the variable-cutoff reference coefficient. -/
namespace FrontiereVariable687

noncomputable def correction (h : ℝ) :=
  11/(12*h)+2-h/4-3/2*h*Real.log h+h/2*(Real.log h)^2

theorem positive : 0 < correction (21743/10000) := by
  let h : ℝ := 21743/10000
  let u := h/2
  have u1 : 1 ≤ u := by norm_num [u,h]
  have up : 0 < u := zero_lt_one.trans_le u1
  have cap := Real.self_le_sinh_iff.mpr (Real.log_nonneg u1)
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log up] at cap
  have split : Real.log h = Real.log 2 + Real.log u := by
    rw [← Real.log_mul (by norm_num) up.ne']
    dsimp [u]
    ring_nf
  have logcap : Real.log h ≤ 776805/1000000 := by
    rw [split]
    norm_num [u,h] at cap ⊢
    linarith only [cap,Real.log_two_lt_d9]
  have decrease := mul_nonneg (sub_nonneg.mpr logcap)
    (show 0 ≤ 3 - (776805/1000000 + Real.log h) by linarith only [logcap])
  change 0 < 11/(12*h)+2-h/4-3/2*h*Real.log h+h/2*(Real.log h)^2
  have diff := mul_nonneg (by norm_num [h] : (0:ℝ) ≤ h/2) decrease
  dsimp [h] at diff ⊢
  nlinarith only [diff]

theorem margin {M : ℝ} (hM : 0 < M) :
    (2+174/1000:ℝ) <
      21743/10000 + (21743/10000)*correction (21743/10000)/M - 1/10000 := by
  have cp := div_pos (mul_pos (by norm_num : (0:ℝ) < 21743/10000) positive) hM
  linarith only [cp]

noncomputable def two_cutoff_value :=
  (7637:ℝ)/3240 - (110801/34992)*Real.log (27/10)
    + (1849/2160)*(Real.log (27/10))^2

theorem two_cutoff_lower : (564:ℝ)/10000 < two_cutoff_value := by
  have ep := Real.exp_pos (1:ℝ)
  have hp : 0 < (27/10:ℝ)/Real.exp 1 := div_pos (by norm_num) ep
  have logbound := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by norm_num) ep.ne',Real.log_exp] at logbound
  have cap : (27/10:ℝ)/Real.exp 1 < 99328/100000 :=
    (div_lt_iff₀ ep).mpr (by linarith only [Real.exp_one_gt_d9])
  have hx : Real.log (27/10) ≤ 99328/100000 := by linarith
  have dec := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ 110801/34992-(1849/2160)*(99328/100000+Real.log (27/10)) by
      linarith only [hx])
  unfold two_cutoff_value
  nlinarith only [dec]

theorem two_cutoff_margin {M : ℝ} (pos : 0 < M) (cap : M ≤ 457/100) :
    (2+183/1000:ℝ) < 43/20+(27/10)*two_cutoff_value/M-1/10000 := by
  have cmp : (331/10000:ℝ) < (27/10)*two_cutoff_value/M := by
    apply (lt_div_iff₀ pos).mpr
    linarith only [cap,two_cutoff_lower]
  linarith only [cmp]

end FrontiereVariable687
#print axioms FrontiereVariable687.margin
#print axioms FrontiereVariable687.two_cutoff_margin
