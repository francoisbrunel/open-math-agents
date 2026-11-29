import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace MotifsIntacts687
open Finset

/-- For a menu of patterns, leave few sites in the union of those entirely
untouched. Each local allowed list can be different for each pattern. -/
theorem few_sites {ι β α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (menu : Finset β) (sites : β → Finset α) (choices : ι → Finset ℕ)
    (allowed : β → ι → Finset ℕ) (sub : ∀ j ∈ menu, ∀ p, allowed j p ⊆ choices p)
    (nonempty : (Fintype.piFinset choices).Nonempty) (reserve : ℕ)
    (budget : (∑ j ∈ menu, (sites j).card * ∏ p, (allowed j p).card)
      ≤ (∏ p, (choices p).card) * reserve) :
    ∃ a ∈ Fintype.piFinset choices,
      ((menu.filter (fun j => a ∈ Fintype.piFinset (allowed j))).biUnion sites).card ≤ reserve := by
  classical
  let all := Fintype.piFinset choices
  let box (j : β) := Fintype.piFinset (allowed j)
  let cost (a : ι → ℕ) := ∑ j ∈ menu, if a ∈ box j then (sites j).card else 0
  have contained (j) (hj : j ∈ menu) : box j ⊆ all := fun a ha =>
    Fintype.mem_piFinset.mpr (fun p => sub j hj p (Fintype.mem_piFinset.mp ha p))
  have exact_cost : (∑ a ∈ all, cost a) = ∑ j ∈ menu, (sites j).card * ∏ p, (allowed j p).card := by
    unfold cost
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have eq : (all.filter fun a => a ∈ box j) = box j := by
      ext a
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨contained j hj h,h⟩⟩
    rw [← sum_filter,eq]
    simp [box,Nat.mul_comm]
  have select : ∃ a ∈ all, cost a ≤ reserve := by
    by_contra! h
    obtain ⟨a,ha⟩ := nonempty
    have strict : (∑ _a ∈ all, reserve) < ∑ a ∈ all, cost a :=
      sum_lt_sum (fun u hu => (h u hu).le) ⟨a,ha,h a ha⟩
    rw [exact_cost] at strict
    exact (by simpa [all] using strict : (∏ p, (choices p).card) * reserve <
      ∑ j ∈ menu, (sites j).card * ∏ p, (allowed j p).card).not_ge budget
  obtain ⟨a,ha,cheap⟩ := select
  refine ⟨a,ha,card_biUnion_le.trans ?_⟩
  simpa only [cost,sum_filter] using cheap

end MotifsIntacts687
#print axioms MotifsIntacts687.few_sites
