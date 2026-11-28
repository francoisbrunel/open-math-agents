import Mathlib.Tactic

namespace SuppressionAleatoire687
open Finset

def probability (t : ℝ) (removed : Bool) := if removed then t else 1-t

/-- The smoothing sample is the expected uncovered mass under
independent row removal, with the same deletion mask for every point. -/
theorem sample {ι α : Type*} [Fintype ι] [DecidableEq ι] (S : Finset α)
    (hit : α → ι → Bool) (t : ℝ) :
    (∑ mask : ι → Bool, (∏ p, probability t (mask p)) *
      ∑ n ∈ S, ∏ p, (if hit n p && !mask p then (0:ℝ) else 1)) =
      ∑ n ∈ S, t^(univ.filter fun p => hit n p = true).card := by
  simp only [mul_sum,← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← Fintype.prod_sum (fun p d => probability t d *
    (if hit n p && !d then (0:ℝ) else 1))]
  rw [← prod_const (b := t) (s := univ.filter fun p => hit n p = true),prod_filter]
  apply prod_congr rfl
  intro p _
  cases hit n p <;> simp [probability]

/-- Expected full-period density for the same deletion masks. -/
theorem reference {ι : Type*} [Fintype ι] [DecidableEq ι] (density : ι → ℝ) (t : ℝ) :
    (∑ mask : ι → Bool, (∏ p, probability t (mask p)) *
      ∏ p, (if mask p then 1 else density p)) =
      ∏ p, (t+(1-t)*density p) := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p d => probability t d * (if d then 1 else density p))]
  apply prod_congr rfl
  intro p _
  simp [probability]

/-- An average discrepancy persists on a positive mass of masks even
after a low-probability exceptional set is discarded. -/
theorem frequent {α : Type*} (S : Finset α) (w err : α → ℝ) (exception : α → Prop)
    [DecidablePred exception] (e : ℝ) (he : 0 ≤ e) (pos : ∀ a ∈ S, 0 ≤ w a)
    (norm : ∑ a ∈ S, w a = 1) (bound : ∀ a ∈ S, err a ≤ 1)
    (signal : e ≤ ∑ a ∈ S, w a * err a)
    (rare : ∑ a ∈ S, (if exception a then w a else 0) ≤ e/4) :
    e/4 ≤ ∑ a ∈ S, (if ¬exception a ∧ e/2 ≤ err a then w a else 0) := by
  have localBound (a) (ha : a ∈ S) : w a * err a ≤
      w a*(e/2) + (if exception a then w a else 0) +
      (if ¬exception a ∧ e/2 ≤ err a then w a else 0) := by
    have hn := pos a ha
    have maxw : w a * err a ≤ w a := by simpa using mul_le_mul_of_nonneg_left (bound a ha) hn
    have base : 0 ≤ w a*(e/2) := by positivity
    by_cases ex : exception a
    · simp [ex]; linarith
    · by_cases big : e/2 ≤ err a
      · simp [ex,big]; linarith
      · simp [ex,big]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge big) hn
  have total := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,norm,one_mul] at total
  linarith

end SuppressionAleatoire687
#print axioms SuppressionAleatoire687.sample
#print axioms SuppressionAleatoire687.reference
#print axioms SuppressionAleatoire687.frequent
