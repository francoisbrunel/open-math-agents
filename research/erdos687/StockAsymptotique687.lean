import BorneProduitNatif687

namespace StockAsymptotique687
open Filter GainVariable687 Transfert687 StockFin687 StockSource687 BorneProduit687
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped Topology Asymptotics

theorem width_lower {r : ℝ} (hr : r < 1) :
    ∀ᶠ z : ℝ in atTop, r*Real.log (Real.log z) ≤ Real.log (width z) := by
  have hu := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have small := Real.isLittleO_log_id_atTop.bound
    (show 0 < (1-r)/2 by linarith)
  filter_upwards [hu.eventually_ge_atTop 2, hu.eventually small,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with z hz hs ht
  let t := Real.log z
  let u := Real.log t
  change 2 ≤ u at hz
  change 2 ≤ t at ht
  have up : 0 < u := by linarith
  have tp : 0 < t := by linarith
  have bound : Real.log u ≤ (1-r)/2*u := by
    change ‖Real.log u‖ ≤ (1-r)/2*‖u‖ at hs
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ u)),
      abs_of_nonneg up.le] using hs
  change r*u ≤ Real.log (t/u^2)
  rw [Real.log_div tp.ne' (pow_pos up _).ne', Real.log_pow]
  change r*u ≤ u-2*Real.log u
  linarith

theorem normalized {b r : ℝ} (bp : 0 < b) (rp : 0 < r) (hr : r < 1)
    (source : referenceStock b) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      (r^2*b)*((height z:ℝ)*Real.log (Real.log z)/(Real.log z)^2) ≤
        ((survivors ⌊z⌋₊ (height z) a).card:ℝ) := by
  unfold referenceStock at source
  have wt : Tendsto width atTop atTop := ErdosSourceReferenceMargin.rootW_tendsto
  have mt := (tendsto_order.mp ReferenceMertens.normalization_tendsto_one).2
    (1/r) ((lt_div_iff₀ rp).mpr (by linarith))
  filter_upwards [source, width_lower hr, wt.eventually mt,
    wt.eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with z raw wbound mertens wbig Lbig
  intro a
  let w := width z
  let Q := OMA_M3.Qm ⌊w⌋₊
  let E := Real.exp Real.eulerMascheroniConstant
  change 2 ≤ w at wbig
  have wp : 0 < w := by linarith
  have lw : 0 < Real.log w := Real.log_pos (by linarith)
  have Lp : 0 < Real.log z := by linarith
  have same : SmallSieveFinite.smallEuler ⌊w⌋₊ = Q := by
    simp only [Q,OMA_M3.Qm,SmallSieveFinite.smallEuler,LargePrimeDeletion.cutoffPrimes,one_div]
  have qp : 0 < Q := by
    rw [← same]
    exact (inv_pos.mpr wp).trans_le (SmallSieveFinite.smallEuler_floor_ge_inv w (by linarith))
  have m : Real.exp (-Real.eulerMascheroniConstant)/(Real.log w*Q) ≤ 1/r := by
    rw [← same]
    simpa only [ReferenceMertens.normalization,← ErdosInverseEuler.smallEuler_eq_primeProduct]
      using mertens.le
  have H : Real.exp (-Real.eulerMascheroniConstant)*r ≤ Real.log w*Q :=
    (div_le_div_iff₀ (mul_pos lw qp) rp).mp m |>.trans_eq (one_mul _)
  have scaled := mul_le_mul_of_nonneg_left H (Real.exp_pos Real.eulerMascheroniConstant).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at scaled
  have h1 := mul_le_mul_of_nonneg_right scaled lw.le
  change r*Real.log (Real.log z) ≤ Real.log w at wbound
  have base : r^2*Real.log (Real.log z) ≤ E*Q*(Real.log w)^2 := by
    dsimp [E]
    nlinarith only [h1,mul_le_mul_of_nonneg_left wbound rp.le]
  obtain ⟨rows,shift⟩ := StockFin687.shift_survivors (height z) ⌊z⌋₊ a
  calc
    _ = (r^2*Real.log (Real.log z))*(b*(height z:ℝ)/(Real.log z)^2) := by ring
    _ ≤ (E*Q*(Real.log w)^2)*(b*(height z:ℝ)/(Real.log z)^2) :=
      mul_le_mul_of_nonneg_right base (by positivity)
    _ = (E*b)*((height z:ℝ)*Q/(scale z)^2) := by
      change _ = (E*b)*((height z:ℝ)*Q/(Real.log z/Real.log w)^2)
      field_simp [lw.ne',Lp.ne']
    _ ≤ _ := (raw rows).trans (by exact_mod_cast shift)

theorem stock {b r d : ℝ} (bp : 0 < b) (rp : 0 < r) (hr : r < 1)
    (source : referenceStock b) (hd : 0 < d) (hh : d ≤ 1/2) :
    stockBound (r^3*b) d := by
  have hc := StockFin687.cutoff_properties hd hh
  have hinf := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  have ht : Tendsto (top d) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [hc,hinf.eventually_ge_atTop (2*c),hinf.eventually_ge_atTop 2,
      eventually_ge_atTop (1:ℕ)] with x cmp hx big xp
    have tp : 0<top d x := div_pos (by exact_mod_cast xp)
      (Real.rpow_pos_of_pos (by linarith : 0<Real.log (x:ℝ)) _)
    change 2*c ≤ Real.log x at hx
    linarith [cmp.2.2.1,Real.log_le_sub_one_of_pos tp]
  unfold stockBound
  filter_upwards [ht.eventually (normalized bp rp hr source), hc,
    hinf.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hinf).eventually_ge_atTop
      (1/(1-r))] with x raw cmp big hhx
  intro a
  let L := Real.log (x:ℝ)
  let t := Real.log (top d x)
  change 2 ≤ L at big
  have Lp : 0 < L := by linarith
  have LL := Real.log_nonneg (by linarith : 1 ≤ L)
  have tp : 0 < t := cmp.1
  have tL : t ≤ L := cmp.2.1
  have lb := Real.log_le_log (by positivity : 0 < L/2) cmp.2.2.1
  rw [Real.log_div Lp.ne' (by norm_num)] at lb
  change 1/(1-r) ≤ Real.log L at hhx
  have hlarge := (div_le_iff₀ (by linarith : 0 < 1-r)).mp hhx
  have logt : r*Real.log L ≤ Real.log t := by
    change Real.log L - Real.log 2 ≤ Real.log t at lb
    linarith only [lb,hlarge,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logtp := (mul_nonneg rp.le LL).trans logt
  have h := raw a
  change (r^2*b)*((length d x:ℝ)*Real.log t/t^2) ≤ _ at h
  calc
    _ = (r^2*b)*((length d x:ℝ)*(r*Real.log L)/L^2) := by
      dsimp [stockUnit,classUnit,L]; ring
    _ ≤ _ := le_trans (by gcongr) h

end StockAsymptotique687

#print axioms StockAsymptotique687.stock
