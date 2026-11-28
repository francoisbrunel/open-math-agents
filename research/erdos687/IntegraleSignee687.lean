import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Evaluation of the three-coordinate signed omission integral. -/
namespace IntegraleSignee687
open Set MeasureTheory
set_option maxHeartbeats 2400000

noncomputable def kernel (a b c : ℝ) : ℝ :=
  let u := a+b+2*c
  let v := 2*a
  let m := 2/a
  let s := m*(2-a)
  let t := m*((2-a)^2+(4-a^2)/2)
  let oddMass := 1/a-a/4
  (m*(u^3-v^3)+3*s*(u^2-v^2)+(3*t-12*oddMass)*(u-v))/(12*a*b*c^2)

private noncomputable def P0 (a b c : ℝ) : ℝ :=
  ((1/6:ℝ)*a*(b)⁻¹ + (-1/6:ℝ)*(1/a^2)*b^2 + (1:ℝ)*(b)⁻¹ + (-1:ℝ)*(1/a^2)*b + (2:ℝ)*(a)⁻¹*(b)⁻¹ + (-2:ℝ)*(1/a^2))*(c)⁻¹ +
  ((1:ℝ)*(1/a^2)*b + (4:ℝ)*(1/a^2) + (4:ℝ)*(1/a^2)*(b)⁻¹)*(Real.log c) +
  ((2:ℝ)*(1/a^2) + (4:ℝ)*(1/a^2)*(b)⁻¹)*c +
  ((2/3:ℝ)*(1/a^2)*(b)⁻¹)*c^2

private noncomputable def K1 (a b : ℝ) : ℝ :=
  ((1/6:ℝ)*a + (1:ℝ) + (2:ℝ)*(a)⁻¹)*(1/b^2) +
  ((-1/6:ℝ)*a + (-20/3:ℝ)*(1/a^2) + (-1:ℝ) + (-2:ℝ)*(a)⁻¹)*(b)⁻¹ +
  ((7/2:ℝ)*(1/a^2))*b +
  ((1/6:ℝ)*(1/a^2))*b^2 +
  ((1:ℝ)*(1/a^2))*b*(Real.log b) +
  ((3:ℝ)*(1/a^2)) +
  ((4:ℝ)*(1/a^2))*(Real.log b) +
  ((4:ℝ)*(1/a^2))*(b)⁻¹*(Real.log b)

private noncomputable def P1 (a b : ℝ) : ℝ :=
  ((-1/6:ℝ)*a + (-1:ℝ) + (-2:ℝ)*(a)⁻¹)*(b)⁻¹ +
  ((-1/6:ℝ)*a + (-20/3:ℝ)*(1/a^2) + (-1:ℝ) + (-2:ℝ)*(a)⁻¹)*(Real.log b) +
  ((3/2:ℝ)*(1/a^2))*b^2 +
  ((1/18:ℝ)*(1/a^2))*b^3 +
  ((1/2:ℝ)*(1/a^2))*b^2*(Real.log b) +
  ((-1:ℝ)*(1/a^2))*b +
  ((4:ℝ)*(1/a^2))*b*(Real.log b) +
  ((2:ℝ)*(1/a^2))*(Real.log b)^2

private noncomputable def K2 (a : ℝ) : ℝ :=
  ((7/3:ℝ)) +
  ((2/9:ℝ))*a +
  ((-1/6:ℝ))*a*(Real.log a) +
  ((-23/9:ℝ))*(1/a^2) +
  ((-1/2:ℝ))*(Real.log a) +
  ((-20/3:ℝ))*(1/a^2)*(Real.log a) +
  ((2:ℝ))*(a)⁻¹*(Real.log a) +
  ((2:ℝ))*(1/a^2)*(Real.log a)^2

private noncomputable def P2 (a : ℝ) : ℝ :=
  ((17/6:ℝ))*a +
  ((11/72:ℝ))*a^2 +
  ((-1/12:ℝ))*a^2*(Real.log a) +
  ((47/9:ℝ))*(a)⁻¹ +
  ((-1/2:ℝ))*a*(Real.log a) +
  ((8/3:ℝ))*(a)⁻¹*(Real.log a) +
  ((1:ℝ))*(Real.log a)^2 +
  ((-2:ℝ))*(a)⁻¹*(Real.log a)^2

private theorem derivP0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P0 a b) (kernel a b x) x := by
  convert! ((((((hasDerivAt_id' x).inv hx.ne').const_mul ((1/6:ℝ)*a*(b)⁻¹ + (-1/6:ℝ)*(1/a^2)*b^2 + (1:ℝ)*(b)⁻¹ + (-1:ℝ)*(1/a^2)*b + (2:ℝ)*(a)⁻¹*(b)⁻¹ + (-2:ℝ)*(1/a^2))).add
    ((Real.hasDerivAt_log hx.ne').const_mul ((1:ℝ)*(1/a^2)*b + (4:ℝ)*(1/a^2) + (4:ℝ)*(1/a^2)*(b)⁻¹))).add
    ((hasDerivAt_id' x).const_mul ((2:ℝ)*(1/a^2) + (4:ℝ)*(1/a^2)*(b)⁻¹))).add
    (((hasDerivAt_id' x).pow 2).const_mul ((2/3:ℝ)*(1/a^2)*(b)⁻¹))) using 1 <;>
    simp only [P0, kernel, id_eq] <;> field_simp [ha.ne', hb.ne', hx.ne'] <;> ring

private theorem integrate0 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ x : ℝ in 1..b, kernel a b x) = K1 a b := by
  have hupper : (1:ℝ) ≤ b := hb
  have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) b) : 0 < x := by
    rw [uIcc_of_le hupper] at hx
    exact zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (kernel a b) (uIcc (1:ℝ) b) := by
    intro x hx
    have hn := (hp hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := first | exact hn | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => derivP0 (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb) (hp hx)) (hc.intervalIntegrable (μ := volume))]
  simp only [P0, K1, Real.log_one]
  field_simp [(zero_lt_one.trans_le ha).ne', (zero_lt_one.trans_le hb).ne'] <;> ring

private theorem derivP1 {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P1 a) (K1 a x) x := by
  convert! ((((((((((hasDerivAt_id' x).inv hx.ne').const_mul ((-1/6:ℝ)*a + (-1:ℝ) + (-2:ℝ)*(a)⁻¹)).add
    ((Real.hasDerivAt_log hx.ne').const_mul ((-1/6:ℝ)*a + (-20/3:ℝ)*(1/a^2) + (-1:ℝ) + (-2:ℝ)*(a)⁻¹))).add
    (((hasDerivAt_id' x).pow 2).const_mul ((3/2:ℝ)*(1/a^2)))).add
    (((hasDerivAt_id' x).pow 3).const_mul ((1/18:ℝ)*(1/a^2)))).add
    ((((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx.ne')).const_mul ((1/2:ℝ)*(1/a^2)))).add
    ((hasDerivAt_id' x).const_mul ((-1:ℝ)*(1/a^2)))).add
    (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).const_mul ((4:ℝ)*(1/a^2)))).add
    (((Real.hasDerivAt_log hx.ne').pow 2).const_mul ((2:ℝ)*(1/a^2)))) using 1 <;>
    (try funext t) <;> (try simp [P1, K1, Pi.pow_apply, Pi.inv_apply, mul_assoc]) <;> field_simp [ha.ne', hx.ne'] <;> ring

private theorem integrate1 {a : ℝ} (ha : 1 ≤ a) :
    (∫ x : ℝ in 1..a, K1 a x) = K2 a := by
  have hupper : (1:ℝ) ≤ a := ha
  have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) a) : 0 < x := by
    rw [uIcc_of_le hupper] at hx
    exact zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (K1 a) (uIcc (1:ℝ) a) := by
    intro x hx
    have hn := (hp hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold K1
    fun_prop (disch := first | exact hn | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => derivP1 (zero_lt_one.trans_le ha) (hp hx)) (hc.intervalIntegrable (μ := volume))]
  simp only [P1, K2, Real.log_one]
  field_simp [(zero_lt_one.trans_le ha).ne'] <;> ring

private theorem derivP2   {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P2 ) (K2  x) x := by
  convert! (((((((((hasDerivAt_id' x).const_mul ((17/6:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul ((11/72:ℝ)))).add
    ((((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx.ne')).const_mul ((-1/12:ℝ)))).add
    (((hasDerivAt_id' x).inv hx.ne').const_mul ((47/9:ℝ)))).add
    (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).const_mul ((-1/2:ℝ)))).add
    ((((hasDerivAt_id' x).inv hx.ne').mul (Real.hasDerivAt_log hx.ne')).const_mul ((8/3:ℝ)))).add
    (((Real.hasDerivAt_log hx.ne').pow 2).const_mul ((1:ℝ)))).add
    ((((hasDerivAt_id' x).inv hx.ne').mul ((Real.hasDerivAt_log hx.ne').pow 2)).const_mul ((-2:ℝ)))) using 1 <;>
    (try funext t) <;> (try simp [P2, K2, Pi.pow_apply, Pi.inv_apply, mul_assoc]) <;> field_simp [hx.ne'] <;> ring

private theorem integrate2  :
    (∫ x : ℝ in 1..2, K2  x) = 49/72 := by
  have hupper : (1:ℝ) ≤ 2 := by norm_num
  have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) 2) : 0 < x := by
    rw [uIcc_of_le hupper] at hx
    exact zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (K2 ) (uIcc (1:ℝ) 2) := by
    intro x hx
    have hn := (hp hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold K2
    fun_prop (disch := first | exact hn | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => derivP2  (hp hx)) (hc.intervalIntegrable (μ := volume))]
  simp only [P2, Real.log_one]
  field_simp <;> ring

theorem triple :
    (∫ a : ℝ in 1..2, ∫ b : ℝ in 1..a, ∫ c : ℝ in 1..b, kernel a b c) = 49/72 := by
  calc
    _ = ∫ a : ℝ in 1..2, K2 a := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ha
      calc
        _ = ∫ b : ℝ in 1..a, K1 a b := by
          apply intervalIntegral.integral_congr
          intro b hb
          rw [uIcc_of_le ha.1] at hb
          exact integrate0 ha.1 hb.1
        _ = _ := integrate1 ha.1
    _ = _ := integrate2

end IntegraleSignee687
#print axioms IntegraleSignee687.triple
