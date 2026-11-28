import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite comparison for a mixture of arbitrary sets of zero rows.
Each realization either has high prime survival or leaves many products
in one common test family. -/
namespace MelangeIncline687
open Finset

theorem survivor_budget {Ω : Type*} (states : Finset Ω) (law prime count : Ω → ℝ)
    {floor scale minimum budget : ℝ}
    (weights : ∀ s ∈ states, 0 ≤ law s) (total : ∑ s ∈ states, law s = 1)
    (floor_pos : 0 ≤ floor) (scale_pos : 0 ≤ scale) (min_pos : 0 < minimum)
    (prime_floor : ∀ s ∈ states, floor ≤ prime s)
    (count_pos : ∀ s ∈ states, 0 ≤ count s)
    (either_case : ∀ s ∈ states, scale*floor ≤ prime s ∨ minimum ≤ count s)
    (test : ∑ s ∈ states, law s*(prime s*count s) ≤ budget) :
    scale*floor ≤ (∑ s ∈ states, law s*prime s) + (scale/minimum)*budget := by
  let c := scale/minimum
  have cp : 0 ≤ c := div_nonneg scale_pos min_pos.le
  have cancel : c*minimum=scale := div_mul_cancel₀ scale min_pos.ne'
  have each (s : Ω) (hs : s ∈ states) :
      scale*floor ≤ prime s + c*(prime s*count s) := by
    have pp := floor_pos.trans (prime_floor s hs)
    rcases either_case s hs with high | many
    · linarith only [high,mul_nonneg cp (mul_nonneg pp (count_pos s hs))]
    · have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left many pp) cp
      have eqn : c*(prime s*minimum)=scale*prime s := by rw [← cancel]; ring
      rw [eqn] at p
      linarith only [p,pp,mul_le_mul_of_nonneg_left (prime_floor s hs) scale_pos]
  calc
    scale*floor = ∑ s ∈ states, law s*(scale*floor) := by rw [← sum_mul,total,one_mul]
    _ ≤ ∑ s ∈ states, law s*(prime s+c*(prime s*count s)) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (each s hs) (weights s hs)
    _ = (∑ s ∈ states, law s*prime s) + c*(∑ s ∈ states, law s*(prime s*count s)) := by
      simp only [mul_add,sum_add_distrib,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro s hs
      ring
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left test cp)

/-- Several common test families can be used at once. Each penalty is
scaled by the number of witnesses forced for that particular family. -/
theorem several_budgets {Ω J : Type*} (states : Finset Ω) (tests : Finset J)
    (law prime : Ω → ℝ) (count : J → Ω → ℝ) (minimum budget : J → ℝ)
    {floor scale : ℝ} (weights : ∀ s ∈ states, 0 ≤ law s)
    (total : ∑ s ∈ states, law s = 1) (floor_pos : 0 ≤ floor)
    (scale_pos : 0 ≤ scale) (prime_floor : ∀ s ∈ states, floor ≤ prime s)
    (min_pos : ∀ j ∈ tests, 0 < minimum j)
    (count_pos : ∀ j ∈ tests, ∀ s ∈ states, 0 ≤ count j s)
    (alternative : ∀ s ∈ states, scale*floor ≤ prime s ∨
      ∃ j ∈ tests, minimum j ≤ count j s)
    (caps : ∀ j ∈ tests, ∑ s ∈ states, law s*(prime s*count j s) ≤ budget j) :
    scale*floor ≤ (∑ s ∈ states, law s*prime s) +
      scale*(∑ j ∈ tests, budget j / minimum j) := by
  classical
  let normalized (s : Ω) := ∑ j ∈ tests, count j s / minimum j
  have nonneg (s : Ω) (hs : s ∈ states) : 0 ≤ normalized s :=
    sum_nonneg fun j hj => div_nonneg (count_pos j hj s hs) (min_pos j hj).le
  have cases' (s : Ω) (hs : s ∈ states) : scale*floor ≤ prime s ∨ 1 ≤ normalized s := by
    rcases alternative s hs with h | ⟨j,hj,hm⟩
    · exact Or.inl h
    · apply Or.inr
      exact ((one_le_div (min_pos j hj)).mpr hm).trans
        (single_le_sum (fun i hi => div_nonneg (count_pos i hi s hs) (min_pos i hi).le) hj)
  have costs : ∑ s ∈ states, law s*(prime s*normalized s) ≤
      ∑ j ∈ tests, budget j / minimum j := by
    calc
      _ = ∑ s ∈ states, ∑ j ∈ tests, (law s*(prime s*count j s))/minimum j := by
        simp only [normalized,Finset.mul_sum,mul_div_assoc]
      _ = ∑ j ∈ tests, (∑ s ∈ states, law s*(prime s*count j s))/minimum j := by
        rw [Finset.sum_comm]
        simp only [div_eq_mul_inv,Finset.sum_mul]
      _ ≤ _ := sum_le_sum fun j hj => div_le_div_of_nonneg_right (caps j hj) (min_pos j hj).le
  simpa using survivor_budget states law prime normalized weights total floor_pos scale_pos
    (show (0:ℝ)<1 by norm_num) prime_floor nonneg cases' costs

end MelangeIncline687
#print axioms MelangeIncline687.survivor_budget
#print axioms MelangeIncline687.several_budgets
