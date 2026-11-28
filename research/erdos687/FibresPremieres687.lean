import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Factorial-moment labels in prime residue classes. -/
namespace FibresPremieres687
open Finset

theorem only_common_vertex {p q H u v : ℕ} (cop : p.Coprime q)
    (room : H < p*q) (hu : u ≤ H) (hv : v ≤ H)
    (first : u ≡ v [MOD p]) (second : u ≡ v [MOD q]) : u=v :=
  ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨first,second⟩).eq_of_lt_of_lt
    (hu.trans_lt room) (hv.trans_lt room)

theorem rooted_labels {V : Type*} [DecidableEq V] (fiber : Finset V)
    {v : V} (inside : v ∈ fiber) {k : ℕ} (positive : 1 ≤ k) :
    ((fiber.powersetCard k).filter (v ∈ ·)).card = (fiber.card-1).choose (k-1) := by
  simpa using card_filter_powersetCard_subset ({v} : Finset V) fiber k
    (singleton_subset_iff.mpr inside) (by simpa using positive)

theorem marked_sum {V : Type*} [DecidableEq V] (vertices : Finset V)
    (labels : Finset (Finset V)) {k : ℕ}
    (sub : ∀ e ∈ labels, e ⊆ vertices) (size : ∀ e ∈ labels, e.card=k) :
    ∑ v ∈ vertices, (labels.filter (v ∈ ·)).card = labels.card*k := by
  calc
    _ = ∑ v ∈ vertices, ∑ e ∈ labels, if v ∈ e then (1:ℕ) else 0 := by
      simp
    _ = ∑ e ∈ labels, ∑ v ∈ vertices, if v ∈ e then (1:ℕ) else 0 := sum_comm
    _ = ∑ _e ∈ labels, k := by
      apply sum_congr rfl
      intro e he
      simpa [Finset.inter_eq_right.mpr (sub e he)] using size e he
    _ = _ := by simp

end FibresPremieres687
#print axioms FibresPremieres687.only_common_vertex
#print axioms FibresPremieres687.rooted_labels
#print axioms FibresPremieres687.marked_sum
