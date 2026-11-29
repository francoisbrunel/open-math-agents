import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace DiagonalesPropres687
open Finset

theorem thin {C : Finset ℕ} (f : ℕ → ℕ) (key : ℕ) (inj : Set.InjOn f C) :
    (C.filter fun j => f j=key).card≤1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ic,ih⟩ := mem_filter.mp hi
  obtain ⟨jc,jh⟩ := mem_filter.mp hj
  exact inj ic jc (ih.trans jh.symm)

theorem pick (C P : Finset ℕ) (left right : ℕ → ℕ → ℕ)
    (injL : ∀ s∈P,Set.InjOn (left s) C) (injR : ∀ s∈P,Set.InjOn (right s) C)
    (many : 2*P.card+1<C.card) :
    ∃ i∈C, ∃ j∈C, i≠j ∧ ∀ s∈P, left s j≠right s i ∧ right s j≠left s i := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<C.card by omega)
  let bad (s : ℕ) := (C.filter fun j => left s j=right s i) ∪
                      (C.filter fun j => right s j=left s i)
  have limit : (P.biUnion bad).card≤2*P.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s∈P,2 := by
        apply sum_le_sum
        intro s hs
        exact (card_union_le _ _).trans (Nat.add_le_add (thin _ _ (injL s hs)) (thin _ _ (injR s hs)))
      _ = _ := by simp [mul_comm]
  have no : ¬C⊆insert i (P.biUnion bad) := by
    intro sub
    have bound := (card_le_card sub).trans (card_insert_le _ _)
    omega
  obtain ⟨j,hj,out⟩ := not_subset.mp no
  refine ⟨i,hi,j,hj,fun eqn => out (by simp [eqn]),?_⟩
  intro s hs
  have ex : j∉bad s := fun mem => out (mem_insert_of_mem (mem_biUnion.mpr ⟨s,hs,mem⟩))
  exact ⟨fun e => ex (mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)),
    fun e => ex (mem_union_right _ (mem_filter.mpr ⟨hj,e⟩))⟩

theorem affine_injective {C : Finset ℕ} {s q : ℕ} (v : ℕ) (unit : s.Coprime q)
    (short : ∀ j∈C,j<s) : Set.InjOn (fun j : ℕ => (v+j*q)%s) C := by
  intro i hi j hj eqn
  have h : v+q*i ≡ v+q*j [MOD s] := by simpa [Nat.ModEq,Nat.mul_comm] using eqn
  have same : i ≡ j [MOD s] := Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_left_cancel' v h)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (short i hi),Nat.mod_eq_of_lt (short j hj)] using same

end DiagonalesPropres687
#print axioms DiagonalesPropres687.pick
#print axioms DiagonalesPropres687.affine_injective
