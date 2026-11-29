import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CoutDeuxSites687
open Finset

def expense (P : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ p ∈ P, if n%p ∈ F p then w p else 0

/-- Two distinct banned residues cost twice at their prime. Savings
from coincident residues are charged only to divisors of the gap. -/
theorem pair_budget (P : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 ≤ w p) (m n : ℕ) (ordered : m ≤ n) :
    expense P F w m + expense P F w n ≤
      (∑ p ∈ P, ((F p).card:ℚ)*w p) + ∑ p ∈ P, if p ∣ n-m then w p else 0 := by
  unfold expense
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hw := pos p hp
  have one (r : ℕ) (h : r∈F p) : w p ≤ ((F p).card:ℚ)*w p := by
    have card : (1:ℚ) ≤ (F p).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨r,h⟩)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right card hw
  have nonnegative : 0 ≤ ((F p).card:ℚ)*w p := mul_nonneg (by positivity) hw
  by_cases hm : m%p ∈ F p <;> by_cases hn : n%p ∈ F p
  · by_cases equal : m%p=n%p
    · have dvd := (Nat.modEq_iff_dvd' ordered).mp (show m ≡ n [MOD p] from equal)
      simpa only [if_pos hm,if_pos hn,if_pos dvd] using add_le_add (one _ hm) (le_refl (w p))
    · have both : ({m%p,n%p}:Finset ℕ) ⊆ F p := by
        intro r hr
        rcases mem_insert.mp hr with h | h
        · rwa [h]
        · rwa [mem_singleton.mp h]
      have size : 2 ≤ (F p).card := by simpa [equal] using card_le_card both
      have size' : (2:ℚ) ≤ (F p).card := by exact_mod_cast size
      have cost := mul_le_mul_of_nonneg_right size' hw
      split_ifs <;> linarith
  · have cost := one _ hm
    split_ifs <;> linarith
  · have cost := one _ hn
    split_ifs <;> linarith
  · split_ifs <;> linarith

end CoutDeuxSites687
#print axioms CoutDeuxSites687.pair_budget
