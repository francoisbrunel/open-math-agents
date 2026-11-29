import ChargesFenetres687
import TestsProteges687

namespace QueueUniforme687
open Finset Distribution687 ChargesFenetres687

/-- Exact unnormalized mean survivor count for an arbitrary prefix stock
when the remaining residues are independently uniform. -/
theorem mean (S P : Finset ℕ) (pos : ∀ p∈P,0<p) :
    (∑ b : Assignment P, (misses P S b).card) = S.card * ∏ p∈P,(p-1) := by
  classical
  have all : choices P ∅=univ := by ext; simp [choices,allowed]
  have h := TestsProteges687.count P ∅ S
  rw [all] at h
  have localCount (n : ℕ) : (∏ p∈P, (allowed (insert n ∅) p).card) = ∏ p∈P,(p-1) := by
    apply prod_congr rfl
    intro p hp
    simp [allowed_card _ (pos p hp)]
  rw [sum_congr rfl (fun n _ => localCount n)] at h
  simpa using h

/-- Changing one row can reduce the full survivor stock only at the
sites hit by its new class, even in the presence of all other rows. -/
theorem change (S P : Finset ℕ) (a b : ℕ → ℕ) (q : ℕ)
    (agree : ∀ p∈P, p≠q → a p=b p) :
    (missed S P a).card ≤ (missed S P b).card + (row S q (b q)).card := by
  classical
  have sub : missed S P a ⊆ missed S P b ∪ row S q (b q) := by
    intro n hn
    obtain ⟨inside,ok⟩ := mem_filter.mp hn
    by_cases hit : n%q=b q%q
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,hit⟩)
    · apply mem_union_left _ (mem_filter.mpr ⟨inside,?_⟩)
      intro p hp
      by_cases eqn : p=q
      · simpa only [eqn] using hit
      · simpa only [←agree p hp eqn] using ok p hp
  exact (card_le_card sub).trans (card_union_le ..)

theorem radius (S P : Finset ℕ) (a b : ℕ → ℕ) (Q : Finset ℕ)
    (agree : ∀ p∈P, p∉Q → a p=b p) (C : ℕ)
    (cap : ∀ p∈Q,(row S p (b p)).card ≤ C) :
    (missed S P a).card ≤ (missed S P b).card+Q.card*C := by
  classical
  have sub : missed S P a ⊆ missed S P b ∪ Q.biUnion (fun p => row S p (b p)) := by
    intro n hn
    obtain ⟨inside,ok⟩ := mem_filter.mp hn
    by_cases yes : ∃ p∈Q,n%p=b p%p
    · obtain ⟨p,hp,hit⟩ := yes
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨inside,hit⟩⟩)
    · push Not at yes
      apply mem_union_left _ (mem_filter.mpr ⟨inside,?_⟩)
      intro p hp
      by_cases inQ : p∈Q
      · exact yes p inQ
      · simpa only [←agree p hp inQ] using ok p hp
  have bound := (card_le_card sub).trans (card_union_le ..)
  have total := (card_biUnion_le (s := Q) (t := fun p => row S p (b p))).trans (sum_le_sum cap)
  simp at total
  omega

end QueueUniforme687
#print axioms QueueUniforme687.mean
#print axioms QueueUniforme687.change
#print axioms QueueUniforme687.radius
