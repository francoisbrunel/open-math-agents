import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ExcesRectangles687
open Finset

theorem explicit_margin :
    (244977:ℝ)/1000000 < 1-Real.log (100/47) ∧
      (5/4:ℝ)*Real.log (100/47) < 189/200 := by
  have h : Real.log (100/47) < (755023:ℝ)/1000000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg
      (show 0 ≤ (755023:ℝ)/1000000 by norm_num) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  constructor <;> linarith

/-- Baseline row densities and a uniform cap turn a covering budget
into a lower bound for the reciprocal mass of enriched rows. -/
theorem enriched {ι : Type*} (ordinary rich : Finset ι) (hit ref : ι → ℝ)
    (tail t K : ℝ)
    (covers : 1-tail ≤ (∑ i ∈ ordinary, hit i) + ∑ i ∈ rich, hit i)
    (usual : ∀ i∈ordinary, hit i ≤ t*ref i)
    (cap : ∀ i∈rich, hit i ≤ K*ref i) :
    1-tail-t*((∑ i ∈ ordinary, ref i) + ∑ i ∈ rich, ref i) ≤
      (K-t)*(∑ i ∈ rich, ref i) := by
  have ho := sum_le_sum usual
  have hr := sum_le_sum cap
  rw [←mul_sum] at ho hr
  nlinarith

/-- If each shift has enough exceptional weight, some single row has
at least its weighted-average incidence across shifts. -/
theorem recurring {ι κ : Type*} (shifts : Finset ι) (primes : Finset κ)
    (w : κ → ℝ) (cost : ι → κ → ℝ) (target : ℝ)
    (positive : 0 < ∑ r ∈ primes, w r)
    (wpos : ∀ r∈primes, 0 ≤ w r)
    (budget : ∀ c∈shifts, target*(∑ r ∈ primes, w r) ≤ ∑ r ∈ primes, w r*cost c r) :
    ∃ r∈primes, (shifts.card:ℝ)*target ≤ ∑ c ∈ shifts, cost c r := by
  classical
  by_contra! h
  have agg := sum_le_sum budget
  simp only [sum_const,nsmul_eq_mul] at agg
  rw [sum_comm] at agg
  have small : (∑ r ∈ primes, ∑ c ∈ shifts, w r * cost c r) <
      ∑ r ∈ primes, w r * ((shifts.card:ℝ)*target) := by
    obtain ⟨r, hr, pos⟩ : ∃ r∈primes, 0 < w r := by
      by_contra! none
      exact positive.not_ge (sum_nonpos none)
    have strict := sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (le_of_lt (h i hi)) (wpos i hi))
      ⟨r,hr,mul_lt_mul_of_pos_left (h r hr) pos⟩
    simpa only [mul_sum] using strict
  rw [←sum_mul] at small
  nlinarith

end ExcesRectangles687
#print axioms ExcesRectangles687.explicit_margin
#print axioms ExcesRectangles687.enriched
#print axioms ExcesRectangles687.recurring
