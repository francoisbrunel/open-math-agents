import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

namespace MouvementUnTrou687
open Finset

variable {α : Type*} [DecidableEq α]

/-- Fixed rows cover F and the changed row covers O before the move
and R afterwards. Distinct residues of the same row are disjoint. -/
theorem after_move (I F O R : Finset α) (separate : Disjoint O R) :
    I \ (F ∪ R) = ((I \ (F ∪ O)) \ R) ∪ ((I ∩ O) \ F) := by
  ext n
  simp only [mem_sdiff, mem_union, mem_inter]
  have forbid := fun (ho : n ∈ O) (hr : n ∈ R) => disjoint_left.mp separate ho hr
  tauto

/-- Every private point of the old row becomes a hole. If it had
at least two, the move cannot lie inside the one-hole component. -/
theorem locked (I F O R : Finset α) (separate : Disjoint O R)
    (two : 2 ≤ ((I ∩ O) \ F).card) : 2 ≤ (I \ (F ∪ R)).card := by
  rw [after_move I F O R separate]
  exact two.trans (card_le_card (subset_union_right))

/-- A single private point can only be exchanged for the previous
hole by moving into the residue class of that hole. -/
theorem exchange (I F O R : Finset α) {u v : α} (separate : Disjoint O R)
    (old : I \ (F ∪ O) = {u}) (priv : (I ∩ O) \ F = {v}) :
    I \ (F ∪ R) = (if u ∈ R then {v} else {u,v}) := by
  rw [after_move I F O R separate, old, priv]
  by_cases h : u ∈ R
  · ext n
    simp [h] <;> aesop
  · ext n
    simp [h] <;> aesop

/-- Closure under the single-row neighbours checked at certified
states excludes arbitrarily long repair paths. -/
theorem closed_component {σ : Type*} (step : σ → σ → Prop) (good : σ → Prop)
    (closed : ∀ s t, good s → step s t → good t) {s t : σ}
    (inside : good s) (path : Relation.ReflTransGen step s t) : good t := by
  induction path with
  | refl => exact inside
  | tail _ edge ih => exact closed _ _ ih edge

end MouvementUnTrou687

#print axioms MouvementUnTrou687.after_move
#print axioms MouvementUnTrou687.locked
#print axioms MouvementUnTrou687.exchange
#print axioms MouvementUnTrou687.closed_component
