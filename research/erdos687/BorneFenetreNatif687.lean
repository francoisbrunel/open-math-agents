import BorneCoefficientNatif687
import FenetreCubiqueNatif687

namespace BorneFenetre687
open Filter OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission
open ErdosBoundaryIntegral ErdosBoundaryLoss Erdos970Dependency.InvariantCostBound CoefficientNatif687
open scoped Asymptotics

theorem first_saving : omissionLossTerm 3 + 96/1000 ≤ majorant 0 := by
  have disc := factorial_discount 0 (49/75) (by norm_num) (by norm_num)
  change omissionLossTerm 3 ≤ _ at disc
  have rewrite_disc : omissionLossTerm 3 ≤ (49/75)*majorant 0 := by
    convert disc using 1 <;> unfold majorant <;> ring
  let t := Real.log 2
  have pos : 0<t := Real.log_pos (by norm_num)
  have lo : (693:ℝ)/1000 ≤ t := by dsimp [t]; linarith only [Real.log_two_gt_d9]
  have hi : t ≤ (694:ℝ)/1000 := by dsimp [t]; linarith only [Real.log_two_lt_d9]
  have factor : 231/100 ≤ 3/t-2 := by
    have h : (431:ℝ)/100 ≤ 3/t := (le_div_iff₀ pos).2 (by linarith only [hi])
    linarith
  have power := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 693/1000) lo 4
  have hmult := mul_le_mul factor power (by positivity) (by linarith only [factor] : 0 ≤ 3/t-2)
  have lower : (277:ℝ)/1000 ≤ majorant 0 := by
    unfold majorant weightedExpTerm expTerm
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.factorial]
    change _ ≤ 1/2*(3/t-2)*(25*(t^4/24))
    linarith only [hmult]
  linarith only [rewrite_disc,lower]

theorem integral_lower : (284:ℝ)/1000 < signedCoefficientI := by
  let loss := fun n : ℕ => omissionLossTerm (n+3)
  have sl : Summable loss := actual_loss_summable.comp_injective (fun _ _ e => Nat.add_right_cancel e)
  have su : Summable majorant :=
    weighted_log_two_tail_hasSum.summable.mul_left ((1:ℝ)/2*(3/Real.log 2-2))
  have rest := (sl.comp_injective (fun _ _ (h : _ + 1 = _ + 1) => Nat.add_right_cancel h)).tsum_le_tsum
    (fun n => actual_omission_factorial_bound (n+1))
    (su.comp_injective (fun _ _ (h : _ + 1 = _ + 1) => Nat.add_right_cancel h))
  have splitL := sl.sum_add_tsum_nat_add 1
  have splitU := su.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at splitL splitU
  have save : (∑' n : ℕ, loss n)+(96:ℝ)/1000 ≤ ∑' n : ℕ, majorant n := by
    change (∑' n : ℕ, loss (n+1)) ≤ ∑' n : ℕ, majorant (n+1) at rest
    have step : loss 0+(96:ℝ)/1000 ≤ majorant 0 := first_saving
    linarith only [splitL,splitU,step,rest]
  linarith only [integral_with_saving save]

theorem upper_one_twentieth : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+1/20:ℝ)) := by
  have ratio : (71:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [integral_lower,ErdosPositiveReference.costMass_lt_eight]
  have root : (61:ℝ)/1000 < rootCoefficient687 := by unfold rootCoefficient687; linarith
  have room : (21/20:ℝ)*(1/40)*(9/4)<(9801/10100)*rootCoefficient687 := by
    linarith only [root]
  have bound := BorneCoefficient687.from_limit (by norm_num) (by norm_num) room
  convert bound using 1 <;> norm_num

end BorneFenetre687
#print axioms BorneFenetre687.upper_one_twentieth
