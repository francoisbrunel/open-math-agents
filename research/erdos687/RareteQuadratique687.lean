import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Square-sum sparsity for finite covering rounds and the factorial
moment cost of a residue with many surviving vertices. -/
namespace RareteQuadratique687
open Finset

theorem test_set {P V : Type*} (colors : Finset P) (vertices : Finset V)
    (weight : P → V → ℝ) {budget : ℝ}
    (bound : ∀ v ∈ vertices, ∑ p ∈ colors, (weight p v)^2 ≤ budget) :
    ∑ p ∈ colors, (∑ v ∈ vertices, weight p v)^2 ≤ (vertices.card:ℝ)^2*budget := by
  calc
    _ ≤ ∑ p ∈ colors, (vertices.card:ℝ) * ∑ v ∈ vertices, (weight p v)^2 :=
      sum_le_sum fun p _ => sq_sum_le_card_mul_sum_sq
    _ = (vertices.card:ℝ) * ∑ v ∈ vertices, ∑ p ∈ colors, (weight p v)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (vertices.card:ℝ) * ∑ _v ∈ vertices, budget :=
      mul_le_mul_of_nonneg_left (sum_le_sum bound) (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

theorem from_cap {P : Type*} (colors : Finset P) (a : P → ℝ) {cap total : ℝ}
    (hn : ∀ p ∈ colors, 0 ≤ a p) (hc : ∀ p ∈ colors, a p ≤ cap)
    (sum_bound : ∑ p ∈ colors, a p ≤ total) (nonneg : 0 ≤ cap) :
    ∑ p ∈ colors, (a p)^2 ≤ cap*total := by
  calc
    _ ≤ ∑ p ∈ colors, cap*a p := sum_le_sum fun p hp => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hc p hp) (hn p hp)
    _ = cap * ∑ p ∈ colors, a p := (Finset.mul_sum ..).symm
    _ ≤ cap*total := mul_le_mul_of_nonneg_left sum_bound nonneg

/-- A fiber with more than j points has enough (j+1)-subsets to
account for every point in excess of j. -/
theorem excess (s j : ℕ) : s ≤ j + s.choose (j+1) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : j ≤ s
    · have hpos := Nat.choose_pos h
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega
    · omega

/-- A relative occupancy deviation controls the number of vertices
in that fiber, as needed when a random root replaces a random residue. -/
theorem bad_incidence {u e z : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e)
    (bad : e*u ≤ |z-u|) : e^2*u*z ≤ (1+e)*(z-u)^2 := by
  have az := abs_nonneg (z-u)
  have eu := mul_nonneg he hu
  have first := mul_nonneg (sub_nonneg.mpr bad) (add_nonneg az eu)
  have second := mul_le_mul_of_nonneg_right bad (mul_nonneg he az)
  have third := mul_le_mul_of_nonneg_left (le_abs_self (z-u)) (mul_nonneg (sq_nonneg e) hu)
  have fourth : e*|z-u|^2=e*(z-u)^2 := by rw [sq_abs]
  nlinarith only [first,second,third,sq_abs (z-u),fourth]

theorem weighted_bad_sum {V : Type*} (bad : Finset V) (z u : V → ℝ)
    {e : ℝ} (he : 0 ≤ e) (hu : ∀ v ∈ bad, 0 ≤ u v)
    (gap : ∀ v ∈ bad, e*(u v) ≤ |z v-u v|) :
    ∑ v ∈ bad, e^2*(u v)*(z v) ≤ (1+e)*∑ v ∈ bad, (z v-u v)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v h => bad_incidence (hu v h) he (gap v h)

end RareteQuadratique687
#print axioms RareteQuadratique687.test_set
#print axioms RareteQuadratique687.from_cap
#print axioms RareteQuadratique687.excess
#print axioms RareteQuadratique687.weighted_bad_sum
