import Mathlib.Tactic

namespace UnionMarginale687
open Finset

theorem fill {I : Type*} [Fintype I] [DecidableEq I] (A : Finset I) (h : ℕ)
    (le : h≤Fintype.card I) :
    ∃ B : Finset I, B.card=h ∧ (A∪B).card=min (Fintype.card I) (A.card+h) := by
  classical
  have total := card_add_card_compl A
  by_cases small : h≤Aᶜ.card
  · obtain ⟨B,sub,eqn⟩ := exists_subset_card_eq small
    have dis : Disjoint A B := disjoint_left.mpr fun x hx hb => (mem_compl.mp (sub hb)) hx
    exact ⟨B,eqn,by rw [card_union_of_disjoint dis,eqn]; omega⟩
  · obtain ⟨B,sub,_,eqn⟩ := exists_subsuperset_card_eq (subset_univ Aᶜ)
      (le_of_not_ge small) (by simpa using le)
    have all : A∪B=univ := eq_univ_of_forall fun i => by
      by_cases h : i∈A
      · exact mem_union_left _ h
      · exact mem_union_right _ (sub (mem_compl.mpr h))
    exact ⟨B,eqn,by rw [all,card_univ]; omega⟩

/-- For one site, align its marginal hit counts so their union is as
large as their sum and the common number of slots permit. -/
theorem saturate {I : Type*} [Fintype I] [DecidableEq I]
    (P : Finset ℕ) (count : ℕ → ℕ) (le : ∀ p∈P, count p≤Fintype.card I) :
    ∃ marks : ℕ → Finset I, (∀ p∈P, (marks p).card=count p) ∧
        (P.biUnion marks).card=min (Fintype.card I) (∑ p∈P,count p) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert p P hp ih =>
    obtain ⟨M,cards,union⟩ := ih fun q hq => le q (mem_insert_of_mem hq)
    obtain ⟨B,bsize,both⟩ := fill (P.biUnion M) (count p) (le _ (mem_insert_self _ _))
    let marks (q : ℕ) := if q=p then B else M q
    have base : P.biUnion marks=P.biUnion M := by
      apply biUnion_congr rfl
      intro q hq
      simp [marks,ne_of_mem_of_not_mem hq hp]
    refine ⟨marks,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · simpa [marks] using bsize
      · simpa [marks,ne_of_mem_of_not_mem hq hp] using cards q hq
    · rw [biUnion_insert,base,sum_insert hp]
      have first : marks p=B := by simp [marks]
      rw [first,union_comm,both,union]
      omega

end UnionMarginale687
#print axioms UnionMarginale687.saturate
