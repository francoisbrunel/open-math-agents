import OAI.NumberTheory.Jacobsthal.Analysis.WeightFutureIntegrals
import Mathlib.Tactic

namespace GainQuart687
open Filter Set MeasureTheory OAI.Erdos970.NumberTheoryLean
open scoped Topology
open LinearSieveFunctions BuchstabBridge DerivativeWeights

noncomputable def gain : ℝ := 50*(f sieveA (101/4)-f sieveA 25)

theorem gain_pos : 0 < gain := by
  have inc : StrictMonoOn (f sieveA) (Ioi 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact (f_continuous sieveA).continuousOn
    · intro s hs
      rw [interior_Ioi] at hs
      change 2 < s at hs
      rw [(f_hasDerivAt hs).deriv]
      exact div_pos (phiEven_pos (by linarith)) (sq_pos_of_pos (by linarith))
  have h := inc (show (25:ℝ) ∈ Ioi 2 by norm_num)
    (show (101/4:ℝ) ∈ Ioi 2 by norm_num) (by norm_num)
  unfold gain
  linarith

theorem cancellation :
    50*f sieveA (101/4) - 2*(∫ s in (2:ℝ)..25, F sieveA (s-1)) = gain := by
  rw [← mass_f_integral sieveA (by norm_num : (2:ℝ) ≤ 25)]
  unfold gain
  ring

theorem beyond_quarter :
    ∃ t : ℝ, 1/4 < t ∧ t < 1/2 ∧
      0 < gain-4*Real.exp Real.eulerMascheroniConstant*Real.log (t/(1/2-t)) := by
  let L := fun t : ℝ => gain-4*Real.exp Real.eulerMascheroniConstant*Real.log (t/(1/2-t))
  have hc : ContinuousAt L (1/4) := by
    dsimp [L]
    fun_prop (disch := norm_num)
  have base : 0 < L (1/4) := by
    dsimp [L]
    norm_num
    exact gain_pos
  have h := (hc.tendsto.eventually (Ioi_mem_nhds base)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (1/4:ℝ) ≤ 𝓝 (1/4))
  have order : ∀ᶠ t in 𝓝[>] (1/4:ℝ), 1/4 < t := self_mem_nhdsWithin
  have upper := (eventually_lt_nhds (by norm_num : (1/4:ℝ) < 1/2)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (1/4:ℝ) ≤ 𝓝 (1/4))
  exact (order.and (upper.and h)).exists

end GainQuart687
#print axioms GainQuart687.gain_pos
#print axioms GainQuart687.cancellation
#print axioms GainQuart687.beyond_quarter
