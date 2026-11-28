import Mathlib.Tactic

namespace CoupesAvecMarge687
open Finset

/-- Shift a signed witness by the tight-set indicator and subtract the
anchor indicator. The loss is the multiplier times the global slack.
Here t and b are the indicators and hits are the selected row incidences. -/
theorem conditional {ι α : Type*} [DecidableEq ι] (P : Finset ι) (S : Finset α)
    (pivot : ι) (hp : pivot ∈ P) (hits : ι → α → ℤ) (w t b : α → ℤ)
    (M C : ℤ) (capacity base cost : ι → ℤ)
    (cover : ∀ n ∈ S, 1 ≤ ∑ p ∈ P, hits p n)
    (positive : ∀ n ∈ S, 0 ≤ w n + M * t n - C * b n)
    (anchor : ∀ n ∈ S, b n * hits pivot n = b n)
    (rows : ∀ p ∈ P, ∑ n ∈ S, w n * hits p n ≤ base p + cost p +
      M * (capacity p - ∑ n ∈ S, t n * hits p n) +
      (if p = pivot then 0 else C * ∑ n ∈ S, b n * hits p n)) :
    (∑ n ∈ S, w n) - ∑ p ∈ P, base p ≤ (∑ p ∈ P, cost p) +
      M * ((∑ p ∈ P, capacity p) - ∑ n ∈ S, t n) := by
  classical
  let v (n : α) := w n + M * t n - C * b n
  have low : ∑ n ∈ S, v n ≤ ∑ p ∈ P, ∑ n ∈ S, v n * hits p n := by
    rw [sum_comm]
    apply sum_le_sum
    intro n hn
    rw [← mul_sum]
    simpa only [v, mul_one] using mul_le_mul_of_nonneg_left (cover n hn) (positive n hn)
  have shift (p) : ∑ n ∈ S, v n * hits p n =
      (∑ n ∈ S, w n * hits p n) + M * (∑ n ∈ S, t n * hits p n) -
      C * (∑ n ∈ S, b n * hits p n) := by
    simp [v, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, mul_sum]
  have localBound (p) (h : p ∈ P) : ∑ n ∈ S, v n * hits p n ≤
      base p + cost p + M * capacity p - (if p = pivot then C * ∑ n ∈ S, b n else 0) := by
    rw [shift]
    have hh := rows p h
    by_cases e : p = pivot
    · subst p
      have equal : (∑ n ∈ S, b n * hits pivot n) = ∑ n ∈ S, b n := sum_congr rfl anchor
      simp only [ite_true, eq_self, add_zero] at hh ⊢
      rw [equal]
      linarith only [hh]
    · simp only [e, ite_false, sub_zero] at hh ⊢
      linarith only [hh]
  have total := low.trans (sum_le_sum localBound)
  simp only [v, sum_sub_distrib, sum_add_distrib, ← mul_sum] at total
  simp [hp] at total
  linarith only [total]

end CoupesAvecMarge687
#print axioms CoupesAvecMarge687.conditional
