import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

namespace PlantationQuatre687
open Finset

/-- Reassign the marked rows arbitrarily. One fresh row per potentially
damaged site suffices. Outside the reserve every prescribed row stays fixed. -/
theorem reassign (I P M R : Finset ℕ) (old proposed : ℕ → ℕ)
    (original : ∀ n ∈ I, ∃ p ∈ P, n % p = old p % p)
    (fresh : Disjoint P R)
    (keep : ∀ p ∈ P, p ∉ M → proposed p = old p)
    (damage : ℕ → Finset ℕ)
    (lost : ∀ n ∈ I, (∀ p ∈ P, n % p ≠ proposed p % p) →
      ∀ p ∈ M, n % p = old p % p → n ∈ damage p)
    (budget : ∑ p ∈ M, (damage p).card ≤ R.card) :
    ∃ a : ℕ → ℕ, (∀ p ∉ R, a p = proposed p) ∧
      ∀ n ∈ I, ∃ p ∈ P ∪ R, n % p = a p % p := by
  classical
  let D := I.filter fun n => ∀ p ∈ P, n % p ≠ proposed p % p
  have inc : D ⊆ M.biUnion damage := by
    intro n hn
    obtain ⟨hi, none⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hit⟩ := original n hi
    have marked : p ∈ M := by
      by_contra hm
      exact none p hp ((keep p hp hm).symm ▸ hit)
    exact mem_biUnion.mpr ⟨p,marked,lost n hi none p marked hit⟩
  have size : D.card ≤ R.card :=
    (card_le_card inc).trans (card_biUnion_le.trans budget)
  obtain ⟨e⟩ : Nonempty (↥D ↪ ↥R) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  let a (p : ℕ) := if h : ∃ n : D, (e n).val = p then (Classical.choose h).val else proposed p
  have fixed (p : ℕ) (hp : p ∉ R) : a p = proposed p := by
    have nope : ¬∃ n : D, (e n).val = p := fun ⟨n,eqn⟩ => hp (eqn ▸ (e n).property)
    exact dif_neg nope
  refine ⟨a,fixed,?_⟩
  intro n hn
  by_cases nd : n ∈ D
  · let j : D := ⟨n,nd⟩
    have ex : ∃ t : D, (e t).val = (e j).val := ⟨j,rfl⟩
    have eqn : Classical.choose ex = j := e.injective (Subtype.ext (Classical.choose_spec ex))
    exact ⟨(e j).val, mem_union_right P (e j).property, by simp only [a,dif_pos ex,eqn]; rfl⟩
  · have yes : ∃ p ∈ P, n % p = proposed p % p := by
      by_contra! none
      exact nd (mem_filter.mpr ⟨hn,none⟩)
    obtain ⟨p,hp,hit⟩ := yes
    exact ⟨p,mem_union_left R hp,by rw [fixed p (Finset.disjoint_left.mp fresh hp)]; exact hit⟩

end PlantationQuatre687
#print axioms PlantationQuatre687.reassign
