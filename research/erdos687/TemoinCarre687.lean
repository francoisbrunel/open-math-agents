import Mathlib.Tactic

namespace TemoinCarre687
open Finset

/-- A single squared multiplier normalized on the zero-hit sites
gives a lower bound for their number for the particular interval. -/
theorem holes (S : Finset ℕ) (hits : ℕ → ℕ) (f : ℕ → ℚ)
    (unit : ∀ n ∈ S, hits n=0 → f n=1) :
    (∑ n ∈ S, (1-(hits n:ℚ))*(f n)^2) ≤ ((S.filter fun n => hits n=0).card:ℚ) := by
  rw [card_filter]
  push_cast
  apply sum_le_sum
  intro n hn
  by_cases zero : hits n=0
  · simp [zero,unit n hn zero]
  · have one : (1:ℚ) ≤ hits n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    simpa [zero] using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr one) (sq_nonneg (f n))

/-- Uniformizing this one signed statistic with error strictly below
its positive reference mean suffices for an upper bound. -/
theorem escape (S : Finset ℕ) (hits : ℕ → ℕ) (f : ℕ → ℚ) (m e : ℚ)
    (unit : ∀ n ∈ S, hits n=0 → f n=1) (room : e<m)
    (estimate : m-(∑ n ∈ S, (1-(hits n:ℚ))*(f n)^2) ≤ e) :
    ∃ n ∈ S, hits n=0 := by
  have h := holes S hits f unit
  by_contra! no
  have emp : (S.filter fun n => hits n=0)=∅ := filter_eq_empty_iff.mpr no
  rw [emp,card_empty,Nat.cast_zero] at h
  linarith

end TemoinCarre687
#print axioms TemoinCarre687.holes
#print axioms TemoinCarre687.escape
