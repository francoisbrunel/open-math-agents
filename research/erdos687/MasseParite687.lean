import PortesExactes687
import Mathlib.MeasureTheory.Group.Integral

namespace MasseParite687
open Set MeasureTheory OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission
open ErdosBoundaryLoss PortesExactes687

noncomputable def profile (k : ℕ) (b y : ℝ) : ℝ :=
  scalarFreeIterate k terminalBlock (2*y+2) b

noncomputable def unitMass (k : ℕ) (b : ℝ) : ℝ := ∫ y : ℝ, 2*profile k b y

private theorem integrable_weight (k : ℕ) (b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun y => w y*profile k b y) := by
  have hc : Continuous (fun y => profile k b y) :=
    (scalarFreeIterate_continuous terminalBlock_continuous k).comp
      (by fun_prop : Continuous (fun y : ℝ => (2*y+2,b)))
  apply (hw.mul hc).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' (K := Icc (1:ℝ) ((k:ℝ)+4)) isCompact_Icc isClosed_Icc
  intro y hy
  change w y * profile k b y = 0
  by_cases low : y < 1
  · rw [profile,scalar_low k (by linarith : 2*y+2 ≤ 4),mul_zero]
  · have hi : (k:ℝ)+4 < y := lt_of_not_ge (fun h => hy ⟨le_of_not_gt low,h⟩)
    rw [profile,scalarFreeIterate_high k (by linarith : 2*(k:ℝ)+10 ≤ 2*y+2),mul_zero]

theorem shifted (k : ℕ) {S : ℝ} (hs : 0 ≤ S) (b : ℝ) :
    scalarTailMass k S b = ∫ y : ℝ, 2*(y+S/2)^2*profile k b y := by
  unfold scalarTailMass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    have low : y ≤ 0 := le_of_not_gt (fun h => hy (mem_Ioi.mpr h))
    rw [scalarTailIntegrand,scalar_low k (by linarith : 2*y+2-S ≤ 4),mul_zero])]
  rw [← integral_add_right_eq_self (scalarTailIntegrand k S b) (S/2)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [scalarTailIntegrand,profile,show 2*(y+S/2)+2-S = 2*y+2 by ring]

theorem second_difference (k : ℕ) {S : ℝ} (hs : 0 ≤ S) (b : ℝ) :
    (scalarTailMass k (S+4) b - 2*scalarTailMass k (S+2) b + scalarTailMass k S b)/2 =
      unitMass k b := by
  let w (a y : ℝ) := 2*(y+a/2)^2*profile k b y
  have hi (a : ℝ) : Integrable (w a) := integrable_weight k b (by fun_prop)
  have diff : Integrable (fun y => w (S+4) y - 2*w (S+2) y) :=
    (hi (S+4)).sub ((hi (S+2)).const_mul 2)
  rw [shifted k (by linarith : 0 ≤ S+4),shifted k (by linarith : 0 ≤ S+2),shifted k hs]
  change ((∫ y, w (S+4) y) - 2*(∫ y, w (S+2) y) + (∫ y, w S y))/2 = _
  rw [← integral_const_mul, ← integral_sub (hi _) ((hi _).const_mul 2),
    ← integral_add diff (hi S)]
  rw [div_eq_inv_mul, ← integral_const_mul]
  unfold unitMass
  apply integral_congr_ae
  filter_upwards with y
  unfold w
  ring

theorem loss_exact (k : ℕ) :
    omissionLossTerm (k+2) =
      scalarTailMass k 0 2 - (if k%2=1 then unitMass k 2 else 0) := by
  rw [← combinedDensity_integral,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have low : y ≤ 0 := le_of_not_gt (fun h => hy (mem_Ioi.mpr h))
      rw [density_exact,scalar_low k (by linarith : 2*y+2 ≤ 4),mul_zero]),
    shifted k (le_refl 0)]
  simp only [zero_div,add_zero]
  by_cases odd : k%2=1
  · rw [if_pos odd,unitMass,← integral_sub
      (integrable_weight k 2 (by fun_prop : Continuous (fun y : ℝ => 2*y^2)))
      (integrable_weight k 2 (by fun_prop : Continuous (fun _ : ℝ => (2:ℝ))))]
    apply integral_congr_ae
    filter_upwards with y
    rw [density_exact,if_pos odd]
    unfold profile
    ring
  · rw [if_neg odd,sub_zero]
    apply integral_congr_ae
    filter_upwards with y
    simp only [density_exact,if_neg odd,sub_zero,profile]

end MasseParite687
#print axioms MasseParite687.second_difference
#print axioms MasseParite687.loss_exact
