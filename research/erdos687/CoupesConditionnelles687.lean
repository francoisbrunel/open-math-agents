import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace CoupesConditionnelles687
open Finset

/-- When the sum of the capacities equals the demand, every covered
point has multiplicity one. The index set here consists of tight points. -/
theorem exact_hits {α : Type*} (S : Finset α) (load : α → ℕ)
    (cover : ∀ n ∈ S, 1 ≤ load n) (budget : ∑ n ∈ S, load n ≤ S.card) :
    ∀ n ∈ S, load n = 1 := by
  intro n hn
  by_contra h
  have hlt : (∑ _i ∈ S, (1 : ℕ)) < ∑ i ∈ S, load i :=
    sum_lt_sum cover ⟨n, hn, by have := cover n hn; omega⟩
  exact not_lt_of_ge budget (by simpa using hlt)

/-- A signed cut can be tested after any restriction of the row families.
Negative weights are valid at points whose multiplicity is exactly one.
The integer cap for each prime need only dominate its still admissible rows. -/
theorem signed_cut {ι α ρ : Type*} (P : Finset ι) (S : Finset α)
    (allowed : ι → ρ → Prop) (hits : ι → ρ → α → ℤ)
    (w : α → ℤ) (cap : ι → ℤ)
    (bound : ∀ p ∈ P, ∀ r, allowed p r → ∑ n ∈ S, w n * hits p r n ≤ cap p)
    (strict : ∑ p ∈ P, cap p < ∑ n ∈ S, w n) :
    ¬ ∃ f : ι → ρ, (∀ p ∈ P, allowed p (f p)) ∧
      (∀ n ∈ S, 1 ≤ ∑ p ∈ P, hits p (f p) n) ∧
      (∀ n ∈ S, w n < 0 → ∑ p ∈ P, hits p (f p) n = 1) := by
  rintro ⟨f, valid, cover, exactOn⟩
  have hw (n) (hn : n ∈ S) : w n ≤ w n * ∑ p ∈ P, hits p (f p) n := by
    by_cases h : w n < 0
    · rw [exactOn n hn h, mul_one]
    · simpa using mul_le_mul_of_nonneg_left (cover n hn) (le_of_not_gt h)
  have htotal : ∑ n ∈ S, w n ≤ ∑ p ∈ P, cap p := calc
    _ ≤ ∑ n ∈ S, w n * ∑ p ∈ P, hits p (f p) n := sum_le_sum hw
    _ = ∑ p ∈ P, ∑ n ∈ S, w n * hits p (f p) n := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun p hp => bound p hp (f p) (valid p hp)
  exact (not_lt_of_ge htotal) strict

/-- A conditional separation lifts to a globally valid inequality. Only
rows beating their baseline while the branch is selected need a penalty. -/
theorem lifted_cut {ι α ρ : Type*} (P : Finset ι) (S : Finset α)
    (f : ι → ρ) (hits : ι → ρ → α → ℤ) (w : α → ℤ) (cap : ι → ℤ)
    (cost : ι → ρ → ℤ) (selected : Prop) [Decidable selected]
    (pos : ∀ p ∈ P, 0 ≤ cost p (f p))
    (bound : selected → ∀ p ∈ P, ∑ n ∈ S, w n * hits p (f p) n ≤ cap p + cost p (f p))
    (cover : ∀ n ∈ S, 1 ≤ ∑ p ∈ P, hits p (f p) n)
    (exactOn : ∀ n ∈ S, w n < 0 → ∑ p ∈ P, hits p (f p) n = 1) :
    (if selected then (∑ n ∈ S, w n) - ∑ p ∈ P, cap p else 0) ≤
      ∑ p ∈ P, cost p (f p) := by
  split_ifs with h
  · by_contra! bad
    have strict : ∑ p ∈ P, (cap p + cost p (f p)) < ∑ n ∈ S, w n := by
      rw [sum_add_distrib]
      omega
    apply signed_cut P S (fun p r => r = f p) hits w (fun p => cap p + cost p (f p)) _ strict
      ⟨f, fun _ _ => rfl, cover, exactOn⟩
    rintro p hp r rfl
    exact bound h p hp
  · exact sum_nonneg pos

end CoupesConditionnelles687
#print axioms CoupesConditionnelles687.exact_hits
#print axioms CoupesConditionnelles687.signed_cut
#print axioms CoupesConditionnelles687.lifted_cut
