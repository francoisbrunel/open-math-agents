import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! The incidence comparison: fixed-level Poisson laws can coexist
with a deterministic cap on the size of every line. -/
namespace Paraboles687
open Finset
open scoped Classical

noncomputable def fiber {F : Type*} [Field F] [Fintype F] (a b c : F) : Finset F :=
  univ.filter fun t => t^2+b=a*t+c

theorem single_cap {F : Type*} [Field F] [Fintype F] (a b c : F) :
    (fiber a b c).card ≤ 2 := by
  classical
  rcases (fiber a b c).eq_empty_or_nonempty with empty | ⟨u, hu⟩
  · simp [empty]
  · have hu' := (mem_filter.mp hu).2
    have sub : fiber a b c ⊆ {u,a-u} := by
      intro t ht
      have ht' := (mem_filter.mp ht).2
      have ident : (t-u)*(t+u-a)=0 := by linear_combination ht' - hu'
      rcases mul_eq_zero.mp ident with h | h
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
      · have eqn : t=a-u := by linear_combination h
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr eqn))
    exact (card_le_card sub).trans card_le_two

theorem line_cap {F : Type*} [Field F] [Fintype F] (a c : F) (shifts : Finset F) :
    (shifts.biUnion (fun b => fiber a b c)).card ≤ 2*shifts.card := by
  classical
  induction shifts using Finset.induction_on with
  | empty => simp
  | @insert b rest fresh ih =>
    rw [biUnion_insert, card_insert_of_notMem fresh]
    exact (card_union_le _ _).trans (by have h := single_cap a b c; omega)

end Paraboles687
#print axioms Paraboles687.single_cap
#print axioms Paraboles687.line_cap
