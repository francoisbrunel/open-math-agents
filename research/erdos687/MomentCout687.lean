import CoutRenouvellement687
import OAI.NumberTheory.Jacobsthal.Probability.StandardDeficitMoments

namespace MomentCout687
open Set Filter MeasureTheory OAI.Erdos970 NumberTheoryLean
open NumberTheoryLean.BuchstabBridge NumberTheoryLean.LinearSieveFunctions
open NumberTheoryLean.DerivativeWeights NumberTheoryLean.NormalizedDeficits
open Erdos970Dependency.StandardBoundary Erdos970Dependency.DeficitIntegralValues
open scoped Topology

/-- The reciprocal terms in the odd flux form the derivative of one deficit. -/
theorem reciprocal :
    IntegrableOn (fun s => (upperDeficit s + lowerDeficit (s-1))/s) (Ioi (1:ℝ)) ∧
    (∫ s in Ioi (1:ℝ), (upperDeficit s + lowerDeficit (s-1))/s) = sieveA-1 := by
  let f (s : ℝ) := (upperDeficit s + lowerDeficit (s-1))/s
  have hd (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) : HasDerivAt upperDeficit (-f s) s := by
    have pos : 0 < s := by change 1 < s at hs; linarith
    convert upperDeficit_hasDerivAt hs using 1
    rw [phiOdd_eq_deficits (le_of_lt hs)]
    dsimp [f]
    field_simp
    <;> ring
  have nonpos (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) : -f s ≤ 0 := by
    change 1 < s at hs
    have hp := (phiOdd_pos s).le
    rw [phiOdd_eq_deficits hs.le] at hp
    have ps : 0 < s := by linarith
    exact neg_nonpos.mpr (div_nonneg ((mul_nonneg_iff_of_pos_left ps).mp hp) ps.le)
  have cont := upperDeficit_continuousOn 1 (Set.mem_Ici.mpr le_rfl)
  have h := integral_Ioi_of_hasDerivAt_of_nonpos cont hd nonpos upperDeficit_tendsto_zero
  refine ⟨integrable_neg_iff.mp (integrableOn_Ioi_deriv_of_nonpos cont hd nonpos upperDeficit_tendsto_zero),?_⟩
  change (∫ s in Ioi (1:ℝ), f s) = _
  rw [integral_neg] at h
  simpa [upperDeficit,F_initial sieveA (s := 1) (by norm_num) (by norm_num)] using
    (show (∫ s in Ioi (1:ℝ), f s) = upperDeficit 1 by linarith)

/-- The first moment of the two sieve deficits is a single Dickman integral. -/
theorem first_moment :
    (∫ s in Ioi (1:ℝ), s*(lowerDeficit s+upperDeficit s)) =
      sieveA*(∫ t in Ioi (0:ℝ), Dickman.rho t) := by
  have shift := integral_shift_Ioi Dickman.rho 0 1
  norm_num only [zero_add] at shift
  calc
    _ = ∫ s in Ioi (1:ℝ), sieveA*Dickman.rho (s-1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 1 < s at hs
      change s*(lowerDeficit s+upperDeficit s) = sieveA*Dickman.rho (s-1)
      rw [deficit_sum,gap_eq_rho hs.le]
      field_simp [show s ≠ 0 by linarith]
    _ = _ := by rw [integral_const_mul,shift]

end MomentCout687

#print axioms MomentCout687.reciprocal
#print axioms MomentCout687.first_moment
