import RecurrenceParite687
import SommeResolvante687
import PariteResolvante687
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SommeParite687
open Set Filter MeasureTheory OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission
open MasseParite687 RecurrenceParite687 PariteResolvante687

theorem nonnegative (k : ℕ) (t : ℝ) : 0 ≤ unitMass k t :=
  integral_nonneg fun y => mul_nonneg (by norm_num)
    (scalarFreeIterate_nonnegative terminalBlock_nonnegative k (2*y+2) t)

theorem all_ranks {t : ℝ} (ha : 1 ≤ t) (hb : t ≤ 2) :
    HasSum (fun k => unitMass k t) (4*A t) := by
  have h (s : ℝ) (hs : 0 ≤ s) := SommeResolvante687.series_eq hs ha hb
  have u := (((h 4 (by norm_num)).sub ((h 2 (by norm_num)).mul_left 2)).add
    (h 0 (le_refl 0))).div_const 2
  have eq (k : ℕ) := second_difference k (le_refl (0:ℝ)) t
  have val := difference 0 t
  simp only [zero_add] at eq val
  simpa only [eq, val, Pi.sub_apply, Pi.add_apply] using u

private noncomputable def rankSum (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range n, unitMass k t

private theorem cont (n : ℕ) : Continuous (rankSum n) :=
  continuous_finsetSum _ (fun k _ => continuous_mass k)

private theorem integrated (n : ℕ) :
    (∫ t : ℝ in 1..2, rankSum (2*n) t) =
      2 * ∑ j ∈ Finset.range n, unitMass (2*j+1) 2 := by
  induction n with
  | zero => simp [rankSum]
  | succ n ih =>
    have eq (t : ℝ) : rankSum (2*(n+1)) t =
        rankSum (2*n) t + (unitMass (2*n+1) t + unitMass (2*n) t) := by
      simp only [rankSum, Nat.mul_succ, Finset.sum_range_succ]
      ring
    simp_rw [eq]
    have integrable : IntervalIntegrable
        (fun t : ℝ => unitMass (2*n+1) t + unitMass (2*n) t) volume 1 2 :=
      ((continuous_mass _).add (continuous_mass _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((cont (2*n)).intervalIntegrable 1 2) integrable,
      ← pair (2*n) (by norm_num : (1:ℝ) ≤ 2) (le_refl _), ih, Finset.sum_range_succ]
    ring

theorem odd_ranks : HasSum (fun j : ℕ => unitMass (2*j+1) 2) (2*(∫ t : ℝ in 1..2, A t)) := by
  let B := fun t => 4*A t
  have one : (1:ℝ) ≤ 2 := by norm_num
  have c : ContinuousOn B (uIcc (1:ℝ) 2) := by
    intro x hx
    rw [uIcc_of_le one] at hx
    have xn := (zero_lt_one.trans_le hx.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold B A
    fun_prop (disch := first | exact xn | positivity)
  have pos (n : ℕ) (t : ℝ) : 0 ≤ rankSum n t := Finset.sum_nonneg fun k _ => nonnegative k t
  have mono (t : ℝ) : Monotone (fun n => rankSum n t) := by
    refine monotone_nat_of_le_succ fun n => ?_
    simpa [rankSum, Finset.sum_range_succ] using nonnegative n t
  have limit := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (1:ℝ)) (b := 2) (F := rankSum) (f := B) (l := atTop) B
    (Eventually.of_forall (fun n => (cont n).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all _ (fun x hx => by
      rw [uIoc_of_le one] at hx
      rw [Real.norm_eq_abs,abs_of_nonneg (pos n x)]
      exact (mono x).ge_of_tendsto ((all_ranks hx.1.le hx.2).tendsto_sum_nat) n)))
    c.intervalIntegrable (ae_of_all _ (fun x hx => by
      rw [uIoc_of_le one] at hx
      exact (all_ranks hx.1.le hx.2).tendsto_sum_nat))
  have times : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h := (limit.comp times).div_const 2
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => nonnegative _ _) _).mpr
  simpa [Function.comp_def, integrated, B, intervalIntegral.integral_const_mul,
      show (4:ℝ) = 2*2 by norm_num, mul_assoc] using h

end SommeParite687
#print axioms SommeParite687.odd_ranks
