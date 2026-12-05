import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace BiaisMilieu687
open Finset

/-- In any ordering the total excess over uniform thinning pays
the whole deficit relative to the product prediction. -/
theorem cumulative (S load prob : ℕ → ℝ)
    (prob0 : ∀ i, 0 ≤ prob i) (prob1 : ∀ i, prob i ≤ 1)
    (step : ∀ i, S (i+1) = S i - load i) (n : ℕ) :
    S 0 * (∏ i ∈ range n, (1-prob i)) - S n ≤
      ∑ i ∈ range n, max (load i - prob i*S i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ,step]
    have ps : 0 ≤ ∑ i ∈ range n, max (load i - prob i*S i) 0 :=
      sum_nonneg (fun _ _ => le_max_right _ _)
    have a := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (prob1 n))
    have b := mul_nonneg ps (prob0 n)
    have c := le_max_left (load n - prob n*S n) 0
    linarith only [a,b,c]

theorem margins :
    (1:ℚ)/2000 < (1/2:ℚ)/2 - (105/100:ℚ)*(3/16) - (105/100-499/500) ∧
    (2:ℚ)/(49/1000) < 41 ∧
    (1:ℚ)/600 < (2/(105/100))*(498/5499)/2 - 41*(41/19959) ∧
    (1:ℚ)/50000 < 1/(1200*41) := by norm_num

end BiaisMilieu687
#print axioms BiaisMilieu687.cumulative
#print axioms BiaisMilieu687.margins
