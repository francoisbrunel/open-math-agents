import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

namespace PermutationCentre687
open Finset

/-- Sites may use any row except their own. The two cardinality
conditions are necessary and sufficient for a one-row-per-site repair. -/
theorem matching {M Q : Finset ℕ} (owner : M → ℕ) (old : ∀ i, owner i ∈ Q) :
    (∃ f : M → ℕ, Function.Injective f ∧ ∀ i, f i ∈ Q ∧ f i ≠ owner i) ↔
    (M.card ≤ Q.card ∧ ∀ p ∈ Q, (univ.filter fun i : M => owner i=p).card ≤ (Q.erase p).card) := by
  classical
  let adj (i : M) := Q.erase (owner i)
  constructor
  · rintro ⟨f,inj,valid⟩
    have total : (univ : Finset M).card ≤ Q.card :=
      card_le_card_of_injOn f (fun i _ => (valid i).1) (fun _ _ _ _ eqn => inj eqn)
    refine ⟨by simpa using total,?_⟩
    intro p hp
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2 ▸ (valid i).2,(valid i).1⟩
    · exact fun _ _ _ _ eqn => inj eqn
  · rintro ⟨total,blocks⟩
    have hall (A : Finset M) : A.card ≤ (A.biUnion adj).card := by
      by_cases empty : A.Nonempty
      · obtain ⟨i,hi⟩ := empty
        by_cases fixed : ∀ j ∈ A, owner j=owner i
        · have sub : A ⊆ univ.filter fun j : M => owner j=owner i :=
            fun j hj => mem_filter.mpr ⟨mem_univ _,fixed j hj⟩
          exact ((card_le_card sub).trans (blocks _ (old i))).trans
            (card_le_card (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩))
        · push Not at fixed
          obtain ⟨j,hj,diff⟩ := fixed
          have sub : Q ⊆ A.biUnion adj := by
            intro p hp
            by_cases eqn : p=owner i
            · exact mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨fun bad => diff (bad.symm.trans eqn),hp⟩⟩
            · exact mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨eqn,hp⟩⟩
          exact ((show A.card≤M.card by simpa using card_le_univ A).trans total).trans (card_le_card sub)
      · simp [not_nonempty_iff_eq_empty.mp empty]
    obtain ⟨f,inj,edge⟩ := (all_card_le_biUnion_card_iff_exists_injective adj).mp hall
    exact ⟨f,inj,fun i => ⟨(mem_erase.mp (edge i)).2,(mem_erase.mp (edge i)).1⟩⟩

end PermutationCentre687
#print axioms PermutationCentre687.matching
