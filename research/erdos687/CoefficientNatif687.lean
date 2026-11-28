import MargeVariableNatif687

/-! Numerical lower bound for the actual signed boundary coefficient.
This uses the proved factorial tail from the source, without changing
the reference tree. -/
namespace CoefficientNatif687
open OAI.Erdos970 ErdosBoundaryIntegral ErdosContinuousOmission
open ErdosOmissionBindings ErdosOmissionTail ErdosBoundaryLoss
open Erdos970Dependency.InvariantCostBound
open scoped BigOperators

noncomputable def majorant (n : ℕ) : ℝ :=
  (1:ℝ)/2*(3/Real.log 2-2)*weightedExpTerm (Real.log 2) (n+4)

theorem integral_with_saving {s : ℝ}
    (saving : (∑' n : ℕ, omissionLossTerm (n+3))+s ≤ ∑' n : ℕ, majorant n) :
    (188:ℝ)/1000+s < signedCoefficientI := by
  let t := Real.log 2
  have lo : (69314:ℝ)/100000 ≤ t := by
    dsimp [t]; linarith only [Real.log_two_gt_d9]
  have hi : t ≤ (69315:ℝ)/100000 := by
    dsimp [t]; linarith only [Real.log_two_lt_d9]
  have lt0 : 0<t := by linarith
  have pow2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 69314/100000) lo 2
  have pow3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 69314/100000) lo 3
  have first : (∑ n ∈ Finset.range 3, omissionLossTerm n) < (21317:ℝ)/10000 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Finset.sum_empty,zero_add,
      actual_first_loss_eq_one,actual_second_loss_value,actual_third_loss_value]
    change 1+(-(35:ℝ)/36-t^2+3*t)+((623:ℝ)/432-(19:ℝ)/12*t+(1:ℝ)/3*t^2) < _
    nlinarith only [hi,pow2]
  have W : (∑' n : ℕ, weightedExpTerm t (n+4)) < (2973:ℝ)/10000 := by
    rw [weighted_log_two_tail_hasSum.tsum_eq]
    change 1+2*t-5/2*t^2-8/3*t^3 < _
    nlinarith only [hi,pow2,pow3]
  have mult : (1:ℝ)/2*(3/t-2)<1165/1000 := by
    have h : 3/t < (433:ℝ)/100 := (div_lt_iff₀ lt0).mpr (by linarith)
    linarith
  have mp : 0 < (1:ℝ)/2*(3/t-2) := mul_pos (by norm_num) log_two_mean_factor_bounds.1
  unfold majorant at saving
  rw [tsum_mul_left] at saving
  have cap : (∑' n : ℕ, omissionLossTerm (n+3))+s < (1165:ℝ)/1000*(2973/10000) :=
    saving.trans_lt ((mul_lt_mul_of_pos_left W mp).trans
      (mul_lt_mul_of_pos_right mult (by norm_num : (0:ℝ)<2973/10000)))
  have split := actual_loss_summable.sum_add_tsum_nat_add 3
  have total := actual_signed_loss_series
  linarith only [first,cap,split,total]

theorem integral_lower : (188:ℝ)/1000 < signedCoefficientI := by
  have summ : Summable (fun n : ℕ => omissionLossTerm (n+3)) :=
    actual_loss_summable.comp_injective (fun _ _ eq => Nat.add_right_cancel eq)
  have tail := summ.tsum_le_tsum actual_omission_factorial_bound
    (weighted_log_two_tail_hasSum.summable.mul_left ((1:ℝ)/2*(3/Real.log 2-2)))
  simpa using integral_with_saving (s := 0) (by simpa only [add_zero,majorant] using tail)

theorem coefficient_lower : (37:ℝ)/1000 < rootCoefficient687 := by
  have ratio : (47:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [integral_lower,ErdosPositiveReference.costMass_lt_eight]
  unfold rootCoefficient687
  linarith

end CoefficientNatif687
#print axioms CoefficientNatif687.coefficient_lower
