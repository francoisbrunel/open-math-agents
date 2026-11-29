import InverseFenetreCentre687
import BandeCentre687

namespace OrdreCentre687
open Filter InverseFenetreCentre687

/-- Convert the source-height criterion to a comparison for every large x. -/
theorem comparison (Y R : ℕ → ℕ) {C : ℝ} (cp : 0<C)
    (big : ∀ᶠ x : ℕ in atTop, x≤Y x)
    (upper : ∀ᶠ x : ℕ in atTop, (Y x:ℝ)≤(x:ℝ)^2/(Real.log x)^2)
    (count : ∀ x : ℕ, 2≤x → (Nat.primeCounting x:ℝ) ≤ 8*x/Real.log x)
    (criterion : ∀ᶠ z : ℕ in atTop, ∀ x y : ℕ,
      z≤x → x≤y → width z ≤ Y x → x≤2*Y x → Y x≤x*x →
      (Y x:ℝ)≤2048*(width z:ℝ) →
      C*z/(Real.log z*Real.log (Real.log (z:ℝ))) < ((y.primesLE\x.primesLE).card:ℝ) →
      (Y x-width z)/2≤R y) :
    ∀ᶠ x : ℕ in atTop, Y x ≤ 3*R (128*x) := by
  have growing : Tendsto Y atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [big,eventually_ge_atTop m] with x hx hm using hm.trans hx
  have zinf := cutoff_tendsto.comp growing
  have realinf := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have linf := Real.tendsto_log_atTop.comp realinf
  have vz := (Real.tendsto_log_atTop.comp linf).comp zinf
  filter_upwards [big,upper,growing.eventually scale,zinf.eventually criterion,
    vz.eventually_ge_atTop C,(linf.comp zinf).eventually_ge_atTop 1,
    linf.eventually_ge_atTop 1,eventually_ge_atTop (256:ℕ)] with x hx ub scales plantAt hV hZ hL xn
  let H := Y x
  let z := cutoff H
  let T := width z
  let h := Real.sqrt H
  change x≤H at hx
  change (H:ℝ)≤(x:ℝ)^2/(Real.log x)^2 at ub
  change C≤Real.log (Real.log (z:ℝ)) at hV
  change 1≤Real.log (z:ℝ) at hZ
  change 1≤Real.log (x:ℝ) at hL
  obtain ⟨_,zupper,ratio,below,above,length⟩ := scales
  change (z:ℝ) ≤ h*Real.log h/8 at zupper
  change (z:ℝ)/Real.log z ≤ h at ratio
  change H≤2048*T at below
  change 32*T≤H at above
  change H≤3*((H-T)/2) at length
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp : 0<h := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<H by omega))
  have lp : 0<Real.log (x:ℝ) := by linarith
  have root : h≤(x:ℝ)/Real.log x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by simpa only [div_pow] using ub⟩
  have hle : h≤x := root.trans (div_le_self xp.le hL)
  have zle : z≤x := by
    have ll := Real.log_le_log hp hle
    have mult := mul_le_mul_of_nonneg_left ll hp.le
    have cap := (le_div_iff₀ lp).mp root
    have zr : (z:ℝ)≤x := by linarith
    exact_mod_cast zr
  have short : H≤x*x := by
    have sqh : h^2=(H:ℝ) := Real.sq_sqrt (Nat.cast_nonneg H)
    have hr : (H:ℝ) ≤ (x:ℝ)*(x:ℝ) := by nlinarith [sq_le_sq' (by linarith) hle]
    exact_mod_cast hr
  have primeRoom := BandeCentre687.reserve xn (count x (by omega))
  have cost : C*z/(Real.log z*Real.log (Real.log (z:ℝ))) ≤ (x:ℝ)/Real.log x := by
    have vp := cp.trans_le hV
    calc
      _ = (C/Real.log (Real.log (z:ℝ)))*((z:ℝ)/Real.log z) := by ring
      _ ≤ 1*h := mul_le_mul ((div_le_one vp).mpr hV) ratio (by positivity) zero_le_one
      _ ≤ _ := by simpa using root
  have got := plantAt x (128*x) zle (by omega) (show T≤H by omega) (by omega) short
    (show (H:ℝ) ≤ 2048*(T:ℝ) by exact_mod_cast below) (cost.trans_lt primeRoom)
  exact length.trans (Nat.mul_le_mul_left 3 got)

end OrdreCentre687
#print axioms OrdreCentre687.comparison
