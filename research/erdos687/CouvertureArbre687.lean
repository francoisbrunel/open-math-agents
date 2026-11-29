import UnionMarginale687
import RecollementArbre687

namespace CouvertureArbre687
open Finset RecollementArbre687

theorem transport {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Finset I) (same : A.card=B.card) :
    ∃ e : Equiv.Perm I, ∀ i, i∈A ↔ e i∈B := by
  classical
  let yes : A ≃ B := Fintype.equivOfCardEq (by simpa using same)
  let no : {i : I // i∉A} ≃ {i : I // i∉B} := Fintype.equivOfCardEq
    (Fintype.card_compl_eq_card_compl _ _ (by simpa using same))
  refine ⟨Equiv.subtypeCongr yes no,fun i => ?_⟩
  by_cases h : i∈A <;> simp [Equiv.subtypeCongr,h]
  exact (no ⟨i,h⟩).property

def hitSlots {I : Type*} [Fintype I] (pred : ℕ → ℕ → ℕ → Prop)
    [∀ n p, DecidablePred (pred n p)]
    (ref : I → ℕ → ℕ) (n p : ℕ) : Finset I := univ.filter fun i => pred n p (ref i p)

theorem one_site {I : Type*} [Fintype I] [DecidableEq I]
    (pred : ℕ → ℕ → ℕ → Prop) [∀ n p, DecidablePred (pred n p)]
    (ref : I → ℕ → ℕ) (P : Finset ℕ) (n : ℕ) :
    ∃ rows : I → ℕ → ℕ, (∀ p, Marginal (fun i => rows i p) (fun i => ref i p)) ∧
      (P.biUnion (hitSlots pred rows n)).card =
        min (Fintype.card I) (∑ p ∈ P,(hitSlots pred ref n p).card) := by
  classical
  obtain ⟨marks,cards,all⟩ := UnionMarginale687.saturate (I:=I) P
    (fun p => (hitSlots pred ref n p).card) (fun p _ => card_le_univ _)
  have align (p : ℕ) : ∃ e : Equiv.Perm I, p∈P →
      ∀ i, i∈marks p ↔ e i∈hitSlots pred ref n p := by
    by_cases hp : p∈P
    · obtain ⟨e,he⟩ := transport _ _ (cards p hp)
      exact ⟨e,fun _ => he⟩
    · exact ⟨Equiv.refl _,fun yes => (hp yes).elim⟩
  choose e he using align
  let rows (i : I) (p : ℕ) := ref (e p i) p
  refine ⟨rows,fun p => ⟨e p,fun _ => rfl⟩,?_⟩
  have eql : P.biUnion (hitSlots pred rows n)=P.biUnion marks := by
    apply biUnion_congr rfl
    intro p hp
    ext i
    simpa [rows,hitSlots] using (he p hp i).symm
  rw [eql,all]

theorem all_sites {I : Type*} [Fintype I] [DecidableEq I]
    (pred : ℕ → ℕ → ℕ → Prop) [∀ n p, DecidablePred (pred n p)]
    (ref : I → ℕ → ℕ) (labels : ℕ → Finset ℕ) (bs : List ℕ)
    (order : TreeOrder labels bs) :
    ∃ rows : I → ℕ → ℕ, (∀ p, Marginal (fun i => rows i p) (fun i => ref i p)) ∧
      ∀ n∈bs, ((labels n).biUnion (hitSlots pred rows n)).card =
        min (Fintype.card I) (∑ p ∈ labels n,(hitSlots pred ref n p).card) := by
  classical
  choose localRows m loc using fun n => one_site pred ref (labels n) n
  obtain ⟨rows,marg,groups⟩ := glue labels ref localRows m bs order
  refine ⟨rows,marg,fun n hn => ?_⟩
  obtain ⟨e,agree⟩ := groups n hn
  let A := (labels n).biUnion (hitSlots pred rows n)
  let B := (labels n).biUnion (hitSlots pred (localRows n) n)
  have matchSlot (i : I) : i∈A ↔ e i∈B := by
    simp only [A,B,mem_biUnion,hitSlots,mem_filter,mem_univ,true_and]
    exact exists_congr fun p => and_congr_right fun hp => by rw [agree i p hp]
  have eql : A.map e.toEmbedding=B := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact (matchSlot j).mp hj
    · intro hi
      exact mem_map.mpr ⟨e.symm i,(matchSlot _).mpr (by simpa using hi),by simp⟩
  exact (show A.card=B.card by rw [←eql,card_map]).trans (loc n)

end CouvertureArbre687
#print axioms CouvertureArbre687.one_site
#print axioms CouvertureArbre687.all_sites
