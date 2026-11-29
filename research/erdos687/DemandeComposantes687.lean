import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

namespace DemandeComposantes687
open Finset
open scoped Nat

/-- Local integer demands add when each available row can serve only
one component. The conclusion also applies after restricting to a
subfamily of components and the labels meeting them. -/
theorem allocation (I P : Finset ℕ) (part row : ℕ → Finset ℕ)
    (owner cap : ℕ → ℕ) (positive : ∀ i∈I, 0<cap i)
    (owned : ∀ p∈P, owner p∈I)
    (bounded : ∀ p∈P, (row p).card≤cap (owner p))
    (covered : ∀ i∈I, part i ⊆ (P.filter fun p => owner p=i).biUnion row) :
    (∑ i ∈ I, (part i).card ⌈/⌉ cap i)≤P.card := by
  classical
  let F (i : ℕ) := P.filter fun p => owner p=i
  have need (i : ℕ) (hi : i∈I) : (part i).card ⌈/⌉ cap i ≤ (F i).card := by
    apply (ceilDiv_le_iff_le_smul (positive _ hi)).mpr
    calc
      _ ≤ ((F i).biUnion row).card := card_le_card (covered i hi)
      _ ≤ ∑ p ∈ F i, (row p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ F i, cap i := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,matchOwner⟩ := mem_filter.mp hp
        simpa [matchOwner] using bounded p hp
      _ = _ := by simp [Nat.mul_comm]
  have partition := card_eq_sum_card_fiberwise (f:=owner) (s:=P) (t:=I) owned
  exact (sum_le_sum need).trans_eq partition.symm

end DemandeComposantes687
#print axioms DemandeComposantes687.allocation
