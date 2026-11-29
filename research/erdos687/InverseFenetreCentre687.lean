import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace InverseFenetreCentre687
open Filter

noncomputable def cutoff (H : ℕ) : ℕ :=
  ⌊Real.sqrt H*Real.log (Real.sqrt H)/8⌋₊

noncomputable def width (z : ℕ) : ℕ := ⌊(z:ℝ)^2/(Real.log z)^2⌋₊

theorem scale : ∀ᶠ H : ℕ in atTop,
    let z := cutoff H
    let T := width z
    Real.sqrt H ≤ z ∧ (z:ℝ) ≤ Real.sqrt H*Real.log (Real.sqrt H)/8 ∧
      (z:ℝ)/Real.log z ≤ Real.sqrt H ∧
      H ≤ 2048*T ∧ 32*T ≤ H ∧ H ≤ 3*((H-T)/2) := by
  have inf := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have growth := Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp inf)
  filter_upwards [growth.eventually_ge_atTop 16,eventually_ge_atTop (4096:ℕ)] with H hL hH
  let h := Real.sqrt H
  let L := Real.log h
  let z := cutoff H
  let T := width z
  have pos : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hp : 0<h := Real.sqrt_pos.mpr pos
  have sq : h^2=(H:ℝ) := Real.sq_sqrt pos.le
  change 16≤L at hL
  have lp : 0<L := by linarith
  have hr : (4096:ℝ)≤H := by exact_mod_cast hH
  have big : 1≤h := by nlinarith
  have u : (z:ℝ) ≤ h*L/8 := Nat.floor_le (by positivity)
  have l : h*L/8 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : h*L/16 ≤ z := by nlinarith [mul_le_mul_of_nonneg_left hL hp.le]
  have hz : h ≤ (z:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hL hp.le]
  have zp : 0<(z:ℝ) := hp.trans_le hz
  have Zlo : L ≤ Real.log (z:ℝ) := Real.log_le_log hp hz
  have Zp : 0 < Real.log (z:ℝ) := lp.trans_le Zlo
  have leH : (z:ℝ)≤h^2 := by
    have hh : L ≤ h := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hh hp.le,sq_nonneg h]
  have Zhi : Real.log (z:ℝ) ≤ 2*L := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log zp leH
  have lo : h/32 ≤ (z:ℝ)/Real.log z :=
    (le_div_iff₀ Zp).mpr (by nlinarith [mul_le_mul_of_nonneg_left Zhi hp.le])
  have up : (z:ℝ)/Real.log z ≤ h/8 :=
    (div_le_iff₀ Zp).mpr (by nlinarith [mul_le_mul_of_nonneg_left Zlo hp.le])
  have raw : (T:ℝ) ≤ ((z:ℝ)/Real.log z)^2 := by
    rw [div_pow]; exact Nat.floor_le (by positivity)
  have next : ((z:ℝ)/Real.log z)^2 < (T:ℝ)+1 := by
    rw [div_pow]; exact Nat.lt_floor_add_one _
  have lower : (H:ℝ) ≤ 2048*(T:ℝ) := by
    nlinarith [sq_le_sq' (by linarith [div_pos zp Zp]) lo]
  have upper : 32*(T:ℝ) ≤ H := by
    nlinarith [sq_le_sq' (by linarith [div_pos zp Zp]) up]
  have lowN : H≤2048*T := by exact_mod_cast lower
  have upN : 32*T≤H := by exact_mod_cast upper
  exact ⟨hz,u,by linarith,lowN,upN,by change H≤3*((H-T)/2); omega⟩

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have inf := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply tendsto_atTop.2
  intro n
  filter_upwards [scale,inf.eventually_ge_atTop (n:ℝ)] with H hs hn
  exact_mod_cast hn.trans hs.1

end InverseFenetreCentre687
#print axioms InverseFenetreCentre687.scale
#print axioms InverseFenetreCentre687.cutoff_tendsto
