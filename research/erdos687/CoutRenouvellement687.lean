import OAI.NumberTheory.Jacobsthal.Estimates.OnePairCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A local deficit for the renewal cost, and its shifted density identities. -/
namespace OAI.Erdos970.CoutRenouvellement687
open Set MeasureTheory Filter
open NumberTheoryLean NumberTheoryLean.BuchstabBridge NumberTheoryLean.DerivativeWeights
open NumberTheoryLean.FinitePathGeometry
open Erdos970Dependency.InvariantDensities Erdos970Dependency.DeficitIntegralValues
open Erdos970Dependency.InvariantCostBound

theorem even_flux {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => (t-2)*phiEven t) (evenDensity s-oddDensity (s-1)) s := by
  have h1 : 1 < s := by linarith
  have hn : s-1 ≠ 0 := by linarith
  rw [evenDensity, indicator_of_mem (show s ∈ Ici (2:ℝ) from hs.le),
    oddDensity, indicator_of_mem (show s-1 ∈ Ici (1:ℝ) by change 1 ≤ s-1; linarith)]
  convert! (((hasDerivAt_id' s).sub_const 2).mul (phiEven_hasDerivAt h1)) using 1 <;>
    simp [oddFactor] <;> field_simp [hn] <;> ring

theorem odd_flux {s : ℝ} (hs : 1 < s) (h3 : s ≠ 3) :
    HasDerivAt (fun t => (t-2+1/t)*phiOdd t) (oddDensity s-evenDensity (s-1)) s := by
  have hn : s ≠ 0 := by linarith
  have hn1 : s-1 ≠ 0 := by linarith
  have hw := ((hasDerivAt_id' s).sub_const 2).add
    ((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id' s) hn)
  rw [oddDensity, indicator_of_mem (show s ∈ Ici (1:ℝ) from hs.le)]
  rcases lt_or_gt_of_ne h3 with low | high
  · rw [evenDensity, indicator_of_notMem (show s-1 ∉ Ici (2:ℝ) by change ¬2 ≤ s-1; linarith)]
    have localEq : phiOdd =ᶠ[nhds s] (fun _ => sieveA) := by
      filter_upwards [Iio_mem_nhds low] with t ht using phiOdd_initial ht.le
    have hd := (hasDerivAt_const s sieveA).congr_of_eventuallyEq localEq
    convert! hw.mul hd using 1 <;> simp [oddFactor, phiOdd_initial low.le] <;>
      field_simp [hn] <;> ring <;> simp
  · rw [evenDensity, indicator_of_mem (show s-1 ∈ Ici (2:ℝ) by change 2 ≤ s-1; linarith)]
    convert! hw.mul (phiOdd_hasDerivAt high) using 1 <;> simp [oddFactor] <;>
      field_simp [hn, hn1] <;> ring

theorem cost_trapezoid {s : ℝ} (hs : 0 < s) :
    cost s ≤ (2*s+1)/(2*s*(s+1)) := by
  let u := 1+1/s
  have hu : 1 ≤ u := by dsimp [u]; linarith [one_div_pos.mpr hs]
  have pos := zero_lt_one.trans_le hu
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hu)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log pos] at h
  change Real.log u ≤ _
  convert h using 1
  dsimp [u]
  field_simp [hs.ne',show s+1 ≠ 0 by linarith]
  <;> ring

private noncomputable def saved (s : ℝ) : ℝ :=
  (Ioc (1:ℝ) 3).indicator (fun t => sieveA*(t+1)/(2*t^3)) s

private theorem interval_saved :
    IntervalIntegrable (fun t : ℝ => sieveA*(t+1)/(2*t^3)) volume 1 3 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hx
  have px : 0 < x := zero_lt_one.trans_le hx.1
  fun_prop (disch := positivity)

private theorem saved_integrable : Integrable saved := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr interval_saved.1

private theorem saved_integral : (∫ s, saved s) = 5*sieveA/9 := by
  rw [show saved = (Ioc (1:ℝ) 3).indicator (fun t => sieveA*(t+1)/(2*t^3)) from rfl,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hd (x : ℝ) (hx : x ∈ uIcc (1:ℝ) 3) :
      HasDerivAt (fun t : ℝ => -sieveA/(2*t)-sieveA/(4*t^2)) (sieveA*(x+1)/(2*x^3)) x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hx
    have xn : 0 < x := zero_lt_one.trans_le hx.1
    convert! (((hasDerivAt_const x (-sieveA)).div
      ((hasDerivAt_id' x).const_mul 2) (mul_ne_zero (by norm_num) xn.ne')).sub
      ((hasDerivAt_const x sieveA).div (((hasDerivAt_id' x).pow 2).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 xn.ne')))) using 1 <;>
      simp <;> field_simp [xn.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd interval_saved]
  ring

private theorem pointwise (s : ℝ) : oddCost s + saved s ≤ oddMajor s := by
  by_cases h : s ∈ Ioc (1:ℝ) 3
  · have sp : 0 < s := zero_lt_one.trans h.1
    have mem : s ∈ Ici (1:ℝ) := h.1.le
    have ph := phiOdd_eq_deficits mem
    rw [phiOdd_initial h.2] at ph
    have eqn : oddMajor s = sieveA/s := by
      rw [oddMajor, indicator_of_mem mem, ph]
      field_simp
    rw [eqn, saved, indicator_of_mem h, oddCost, oddDensity, indicator_of_mem mem]
    have m := mul_le_mul_of_nonneg_left (cost_trapezoid sp)
      (mul_nonneg (oddFactor_bounds h.1.le).1 (phiOdd_pos s).le)
    rw [phiOdd_initial h.2] at m ⊢
    calc
      _ ≤ (oddFactor s*sieveA)*((2*s+1)/(2*s*(s+1)))+sieveA*(s+1)/(2*s^3) :=
        add_le_add m (le_refl _)
      _ = _ := by unfold oddFactor; field_simp [sp.ne',show s+1 ≠ 0 by linarith]; ring
  · simpa [saved, indicator_of_notMem h] using oddCost_le_major s

theorem cost_upper_sharp : costMass ≤ 13*sieveA/9 := by
  have h := integral_mono (oddCost_integrable.add saved_integrable) oddMajor_integrable pointwise
  change (∫ s, oddCost s + saved s) ≤ ∫ s, oddMajor s at h
  rw [integral_add oddCost_integrable saved_integrable, saved_integral, oddMajor,
    integral_indicator measurableSet_Ici, odd_majorant_integral.2] at h
  unfold costMass
  linarith [even_cost_bound]

theorem cost_upper : costMass ≤ 14*sieveA/9 := by
  linarith [cost_upper_sharp, phiOdd_pos 1, phiOdd_initial (s := 1) (by norm_num)]

/-- Keep the odd contribution separate so that a sharper even estimate
can be substituted without discarding its saving. -/
theorem odd_cost_reduced : (∫ s, oddCost s) ≤ sieveA+1-5*sieveA/9 := by
  have h := integral_mono (oddCost_integrable.add saved_integrable) oddMajor_integrable pointwise
  change (∫ s, oddCost s + saved s) ≤ ∫ s, oddMajor s at h
  rw [integral_add oddCost_integrable saved_integrable, saved_integral, oddMajor,
    integral_indicator measurableSet_Ici, odd_majorant_integral.2] at h
  linarith

end OAI.Erdos970.CoutRenouvellement687
#print axioms OAI.Erdos970.CoutRenouvellement687.even_flux
#print axioms OAI.Erdos970.CoutRenouvellement687.odd_flux
#print axioms OAI.Erdos970.CoutRenouvellement687.cost_upper
#print axioms OAI.Erdos970.CoutRenouvellement687.cost_upper_sharp
