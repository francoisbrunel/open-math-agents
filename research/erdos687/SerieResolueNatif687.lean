import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference
import Resolvante687

/-! Resolvent majorant for the upstream infinite loss series. -/
namespace SerieResolue687
open Set MeasureTheory Resolvante687 OAI.Erdos970
open ErdosOmissionTail ErdosContinuousOmission

theorem resolvent_nonneg {S h : ℝ} (hS : 0 ≤ S) (h1 : 1 ≤ h) (h2 : h ≤ 2) :
    0 ≤ Resolvante687.resolvent S h := by
  rw [← integrate2 S h h1]
  apply intervalIntegral.integral_nonneg h1
  intro a ha
  rw [← integrate1 S h a ha.1]
  apply intervalIntegral.integral_nonneg ha.1
  intro b hb
  rw [← integrate0 S h a b ha.1 hb.1]
  apply intervalIntegral.integral_nonneg hb.1
  intro c hc
  have av : 0 ≤ 2*a := by linarith [ha.1]
  have diff : 2*a ≤ a+b+2*c := by linarith [ha.2,h2,hb.1,hc.1]
  have d2 := sub_nonneg.mpr (pow_le_pow_left₀ av diff 2)
  have d3 := sub_nonneg.mpr (pow_le_pow_left₀ av diff 3)
  have d1 := sub_nonneg.mpr diff
  have va := sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans ha.1) ha.2 2)
  have me : 0 ≤ S+h-a := by linarith [ha.2]
  have ap := zero_lt_one.trans_le ha.1
  have bp := zero_lt_one.trans_le hb.1
  have cp := zero_lt_one.trans_le hc.1
  have hp := zero_lt_one.trans_le h1
  unfold kernel
  dsimp only
  positivity

private theorem outer_diagonal {S a : ℝ} (ha : 1 ≤ a) :
    outer S a a = ∫ b : ℝ in 1..a, ∫ c : ℝ in 1..b,
      lastWindowCoefficient S a b c/(a*b*c) := by
  rw [← integrate1 S a a ha]
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le ha] at hb
  rw [← integrate0 S a a b ha hb.1]
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hb.1] at hc
  unfold kernel lastWindowCoefficient
  dsimp only
  field_simp [(zero_lt_one.trans_le ha).ne', (zero_lt_one.trans_le hb.1).ne',
    (zero_lt_one.trans_le hc.1).ne']
  <;> ring

theorem balance {S h : ℝ} (hS : 0 ≤ S) (h1 : 1 ≤ h) (h2 : h ≤ 2) :
    Resolvante687.resolvent S h = scalarTailMass 0 S h + ∫ x : ℝ in 1..h, Resolvante687.resolvent (S+x) x/x := by
  have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) h) : 0 < x := by
    rw [uIcc_of_le h1] at hx
    exact zero_lt_one.trans_le hx.1
  have c1 : ContinuousOn (fun x : ℝ => Resolvante687.resolvent (S+x) x/x) (uIcc (1:ℝ) h) := by
    intro x hx
    have n := (hp hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold Resolvante687.resolvent
    fun_prop (disch := first | exact n | positivity)
  have c2 : ContinuousOn (fun x : ℝ => outer S x x) (uIcc (1:ℝ) h) := by
    intro x hx
    have n := (hp hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold outer
    fun_prop (disch := first | exact n | positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => deriv3 S (hp hx)) ((c1.add c2).intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_add c1.intervalIntegrable c2.intervalIntegrable,
    initial, sub_zero] at he
  have z : (∫ x : ℝ in 1..h, outer S x x) = scalarTailMass 0 S h := by
    rw [scalarTailMass_zero_triple hS h1 h2]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h1] at hx
    exact outer_diagonal hx.1
  rw [z] at he
  linarith

theorem partial_le (n : ℕ) {S b : ℝ} (hS : 0 ≤ S) (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    (∑ k ∈ Finset.range n, scalarTailMass k S b) ≤ Resolvante687.resolvent S b := by
  induction n generalizing S b with
  | zero => simpa using resolvent_nonneg hS h1 h2
  | succ n ih =>
    rw [Finset.sum_range_succ',balance hS h1 h2]
    have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) b) : 0 < x := by
      rw [uIcc_of_le h1] at hx
      exact zero_lt_one.trans_le hx.1
    have c (k : ℕ) : ContinuousOn (fun x : ℝ => scalarTailMass k (S+x) x/x) (uIcc (1:ℝ) b) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hh : Continuous (fun x : ℝ => scalarTailMass k (S+x) x) :=
        (scalarTailMass_continuous k).comp (by fun_prop : Continuous (fun x : ℝ => (S+x,x)))
      exact hh.continuousAt.div continuousAt_id (hp hx).ne'
    have cr : ContinuousOn (fun x : ℝ => Resolvante687.resolvent (S+x) x/x) (uIcc (1:ℝ) b) := by
      intro x hx
      have n := (hp hx).ne'
      apply ContinuousAt.continuousWithinAt
      unfold Resolvante687.resolvent
      fun_prop (disch := first | exact n | positivity)
    simp_rw [scalarTailMass_succ _ hS h1 h2]
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (c k).intervalIntegrable)]
    have cmp := intervalIntegral.integral_mono_on (μ := volume) h1
      (IntervalIntegrable.sum (Finset.range n) (fun k _ => (c k).intervalIntegrable))
      cr.intervalIntegrable (fun x hx => by
        simp only [Finset.sum_apply]
        change (∑ k ∈ Finset.range n, scalarTailMass k (S+x) x/x) ≤
          Resolvante687.resolvent (S+x) x/x
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right
          (ih (by linarith [hx.1] : 0 ≤ S+x) hx.1 (hx.2.trans h2)) (by linarith [hx.1]))
    simp only [Finset.sum_apply] at cmp
    linarith only [cmp]

open ErdosBoundaryIntegral ErdosOmissionBindings ErdosBoundaryLoss

theorem integral_lower : (341:ℝ)/1000 < signedCoefficientI := by
  have summ : Summable (fun k : ℕ => omissionLossTerm (k+2)) :=
    actual_loss_summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have cap : (∑' k : ℕ, omissionLossTerm (k+2)) ≤ Resolvante687.resolvent 0 2 := by
    apply le_of_tendsto summ.hasSum.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro n
    exact (Finset.sum_le_sum (fun k _ => actual_loss_le_scalarTailMass k)).trans
      (partial_le n (by norm_num) (by norm_num) (by norm_num))
  rw [endpoint] at cap
  have split := actual_loss_summable.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Finset.sum_empty,zero_add,
    actual_first_loss_eq_one,actual_second_loss_value] at split
  have lo : (69314:ℝ)/100000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hi : Real.log 2 ≤ (69315:ℝ)/100000 := by linarith only [Real.log_two_lt_d9]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 69314/100000) lo 2
  nlinarith only [actual_signed_loss_series, split, cap, sq, hi]

end SerieResolue687
#print axioms SerieResolue687.partial_le
#print axioms SerieResolue687.integral_lower
