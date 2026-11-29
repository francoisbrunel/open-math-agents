import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

namespace CouplageFenetres687
open Finset

/-- Match two exact rational laws after replicating their atoms on an
equal number of indices. A common half-degree bound suffices on both sides. -/
theorem couple (N : ℕ) (row : Fin N → Finset (Fin N))
    (left : ∀ i, N ≤ 2*(row i).card)
    (right : ∀ j, N ≤ 2*(univ.filter (fun i => j∈row i)).card) :
    ∃ f : Fin N → Fin N, Function.Bijective f ∧ ∀ i, f i∈row i := by
  classical
  have hall (T : Finset (Fin N)) : T.card ≤ (T.biUnion row).card := by
    by_cases empty : T = ∅
    · simp [empty]
    by_cases small : 2*T.card ≤ N
    · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
      have sub : row i ⊆ T.biUnion row := fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
      exact (show T.card ≤ (row i).card by have := left i; omega).trans (card_le_card sub)
    · have full : T.biUnion row = univ := by
        apply eq_univ_of_forall
        intro j
        by_contra absent
        let C := univ.filter fun i => j∈row i
        have dis : Disjoint T C := disjoint_left.mpr fun i hi hC => absent
          (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hC).2⟩)
        have count := card_le_univ (T ∪ C)
        rw [card_union_of_disjoint dis,Fintype.card_fin] at count
        have col : N ≤ 2*C.card := right j
        omega
      rw [full]
      exact card_le_univ T
  obtain ⟨f,inj,allowed⟩ := (all_card_le_biUnion_card_iff_exists_injective row).mp hall
  exact ⟨f,⟨inj,Finite.surjective_of_injective inj⟩,allowed⟩

end CouplageFenetres687
#print axioms CouplageFenetres687.couple
