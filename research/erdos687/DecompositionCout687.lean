import FluxTotal687
import MomentCout687

namespace DecompositionCout687
open Set Filter MeasureTheory OAI.Erdos970 NumberTheoryLean
open NumberTheoryLean.DerivativeWeights NumberTheoryLean.NormalizedDeficits
open NumberTheoryLean.LinearSieveFunctions NumberTheoryLean.BuchstabBridge
open NumberTheoryLean.DeficitFutureIntegrals Erdos970Dependency.DeficitIntegralValues
open Erdos970Dependency.StandardBoundary FluxTotal687
open scoped Topology

noncomputable def band (a : ℝ) (f : ℝ → ℝ) := (Ici a).indicator f
noncomputable def mainPart (s : ℝ) :=
  band 2 (fun t => (t-2)*lowerDeficit t) s + band 1 (fun t => (t-2)*upperDeficit t) s
noncomputable def shiftedPart (s : ℝ) :=
  band 1 (fun t => (t-1)*upperDeficit t) s + band 0 (fun t => (t-1)*lowerDeficit t) s
noncomputable def remainder := band 1 (fun s => (upperDeficit s+lowerDeficit (s-1))/s)

theorem local_eq (s : ℝ) : (first s+second s)/s =
    mainPart s+shiftedPart (s-1)+remainder s := by
  unfold first second mainPart shiftedPart remainder band
  by_cases h2 : 2 ≤ s
  · have h1 : 1 ≤ s := by linarith
    have a : 1 ≤ s-1 := by linarith
    have b : 0 ≤ s-1 := by linarith
    simp only [Set.indicator,mem_Ici,h1,h2,a,b,ite_true,phiOdd_eq_deficits h1,phiEven_eq_deficits h2]
    field_simp [show s ≠ 0 by linarith]
    <;> ring
  · by_cases h1 : 1 ≤ s
    · have a : ¬1 ≤ s-1 := by linarith
      have b : 0 ≤ s-1 := by linarith
      simp only [Set.indicator,mem_Ici,h1,h2,a,b,ite_true,ite_false,phiOdd_eq_deficits h1]
      field_simp [show s ≠ 0 by linarith]
      <;> ring
    · have a : ¬1 ≤ s-1 := by linarith
      have b : ¬0 ≤ s-1 := by linarith
      simp [Set.indicator,mem_Ici,h1,h2,a,b]

theorem weighted_integrals :
    IntegrableOn (fun s : ℝ => s*lowerDeficit s) (Ioi 1) ∧
    IntegrableOn (fun s : ℝ => s*upperDeficit s) (Ioi 1) := by
  have h0 : IntegrableOn Dickman.rho (Ioi 0) := by
    simpa only [pow_zero,one_mul] using rho_moment_integrable 0
  have maj := (integrableOn_shift_Ioi h0 1).const_mul sieveA
  rw [zero_add] at maj
  constructor
  · apply maj.mono' ((continuous_id.mul lowerDeficit_continuous).aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1:ℝ)))] with s hs
    have hh := (deficit_mass_bounds (le_of_lt hs)).1
    change ‖s*lowerDeficit s‖ ≤ sieveA*Dickman.rho (s-1)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  · have cont : ContinuousOn (fun s : ℝ => s*upperDeficit s) (Ioi 1) :=
      continuous_id.continuousOn.mul (upperDeficit_continuousOn.mono Ioi_subset_Ici_self)
    apply maj.mono' (cont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1:ℝ)))] with s hs
    have hh := (deficit_mass_bounds (le_of_lt hs)).2
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2

theorem lower_all : IntegrableOn (fun s : ℝ => s*lowerDeficit s) (Ioi 0) := by
  have full := ((continuous_id.mul lowerDeficit_continuous).integrableOn_Icc
    (a := (0:ℝ)) (b := 1)).union weighted_integrals.1
  rw [Icc_union_Ioi_eq_Ici (by norm_num : (0:ℝ) ≤ 1)] at full
  exact full.mono_set Ioi_subset_Ici_self

end DecompositionCout687

#print axioms DecompositionCout687.local_eq
#print axioms DecompositionCout687.weighted_integrals
