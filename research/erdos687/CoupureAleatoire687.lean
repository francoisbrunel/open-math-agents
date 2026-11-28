import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! Two simultaneous witnesses for optimizing the cutoff after sampling. -/
namespace CoupureAleatoire687
open Finset

def test (S zeros sampled : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => (∀ p ∈ zeros, n%p ≠ 0) ∧ (∀ p ∈ sampled, n%p ≠ a p % p)

theorem lower (S P U A : Finset ℕ) (a : ℕ → ℕ) (usable : U ⊆ P) (comparable : U ⊆ A ∨ A ⊆ U) :
    min (test S P A a).card (test S (P \ A) P a).card ≤ (test S (P \ U) U a).card := by
  classical
  rcases comparable with h | h
  · apply (min_le_left _ _).trans
    apply Finset.card_le_card
    intro n hn
    obtain ⟨inn,zero,sample⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨inn,fun p hp => zero p (mem_sdiff.mp hp).1,
      fun p hp => sample p (h hp)⟩
  · apply (min_le_right _ _).trans
    apply Finset.card_le_card
    intro n hn
    obtain ⟨inn,zero,sample⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨inn,fun p hp => zero p (mem_sdiff.mpr
      ⟨(mem_sdiff.mp hp).1,fun old => (mem_sdiff.mp hp).2 (h old)⟩),
      fun p hp => sample p (usable hp)⟩

end CoupureAleatoire687
#print axioms CoupureAleatoire687.lower
