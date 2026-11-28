import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SeuilPuissance687
open Set MeasureTheory

theorem coefficient {α : ℝ} (lo : 1 < α) (hi : α < 2) :
    (∫ t in α/2..1, 2*α/(t*(α-t))) = 2*Real.log (1/(α-1)) := by
  let f (t : ℝ) := 2*(Real.log t-Real.log (α-t))
  have order : α/2 ≤ 1 := by linarith
  have der (t : ℝ) (hp : 0 < t) (ha : t < α) :
      HasDerivAt f (2*α/(t*(α-t))) t := by
    have h := ((Real.hasDerivAt_log hp.ne').sub
      ((Real.hasDerivAt_log (sub_pos.mpr ha).ne').comp t
        ((hasDerivAt_const t α).sub (hasDerivAt_id t)))).const_mul 2
    change HasDerivAt f (2*(t⁻¹-(α-t)⁻¹*(0-1))) t at h
    convert h using 1
    field_simp [hp.ne',(sub_pos.mpr ha).ne']
    <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le order
    (f := f) (fun t ht => (der t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
    (fun t ht => der t (by linarith [ht.1]) (by linarith [ht.2]))
    (show IntervalIntegrable (fun t : ℝ => 2*α/(t*(α-t))) volume (α/2) 1 by
      apply ContinuousOn.intervalIntegrable_of_Icc order
      apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      intro t ht
      exact mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (show α-t ≠ 0 by linarith [ht.2]))
  rw [h]
  simp [f,show α-α/2=α/2 by ring,one_div,Real.log_inv]

theorem threshold {α : ℝ} (lo : 1 < α) :
    2*Real.log (1/(α-1)) < 1 ↔ 1+Real.exp (-(1/2:ℝ)) < α := by
  rw [one_div,Real.log_inv]
  have pos : 0 < α-1 := by linarith
  rw [show 1+Real.exp (-(1/2:ℝ)) < α ↔ Real.exp (-(1/2:ℝ)) < α-1 by constructor <;> intro h <;> linarith,
    ← Real.lt_log_iff_exp_lt pos]
  constructor <;> intro h <;> linarith

theorem prefix_margin {α η : ℝ} (lo : 1 < α) (pos : 0 < η) :
    0 < 1-2*Real.log (1/(α-1))-Real.log (1/(2*η)) ↔
      1/(2*Real.exp 1*(α-1)^2) < η := by
  have ha : 0 < α-1 := by linarith
  have hb : 0 < 2*η := by positivity
  have hlog := Real.log_mul (pow_ne_zero 2 ha.ne') hb.ne'
  rw [Real.log_pow] at hlog
  simp only [one_div, Real.log_inv]
  rw [show 0 < 1-2*(-Real.log (α-1))-(-Real.log (2*η)) ↔
    -1 < Real.log ((α-1)^2*(2*η)) by
      rw [hlog]
      norm_num only [Nat.cast_ofNat]
      constructor <;> intro h <;> linarith,
    Real.lt_log_iff_exp_lt (mul_pos (pow_pos ha 2) hb),Real.exp_neg]
  simp only [← one_div]
  change 1 / Real.exp 1 < (α-1)^2*(2*η) ↔ 1/(2*Real.exp 1*(α-1)^2) < η
  rw [div_lt_iff₀ (Real.exp_pos 1),div_lt_iff₀ (by positivity : 0 < 2*Real.exp 1*(α-1)^2)]
  ring_nf

theorem example_margin :
    0 < 1-2*Real.log (1/((5/3:ℝ)-1))-Real.log (1/(2*(5/12:ℝ))) := by
  apply (prefix_margin (by norm_num) (by norm_num)).2
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [Real.exp_one_gt_d9]

end SeuilPuissance687

#print axioms SeuilPuissance687.coefficient
#print axioms SeuilPuissance687.threshold
#print axioms SeuilPuissance687.prefix_margin
#print axioms SeuilPuissance687.example_margin
