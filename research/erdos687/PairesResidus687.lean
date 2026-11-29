import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace PairesResidus687
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def aligned (A : Finset α) (e : α ≃ α) := A.filter fun u => e u ∈ A
def pairs (A : Finset α) (e : α ≃ α) := (A ×ˢ A).filter fun t => e t.1 ≠ t.2

theorem excluded_pairs (A : Finset α) (e : α ≃ α) :
    (pairs A e).card + (aligned A e).card = A.card^2 := by
  classical
  have diag : ((A ×ˢ A).filter fun t => e t.1 = t.2).card = (aligned A e).card := by
    apply card_bij' (fun t _ => t.1) (fun u _ => (u,e u))
    · intro t ht
      obtain ⟨mem,eq⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_product.mp mem).1,eq.symm ▸ (mem_product.mp mem).2⟩
    · intro u hu
      obtain ⟨ha,hb⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩
    · intro t ht
      exact Prod.ext rfl (mem_filter.mp ht).2
    · intro u _
      rfl
  rw [← diag]
  simpa [pairs, pow_two, Nat.add_comm] using
    (card_filter_add_card_filter_not (s := A ×ˢ A) (fun t => e t.1 = t.2))

theorem overlap (A : Finset α) (e : α ≃ α) :
    2*A.card ≤ Fintype.card α + (aligned A e).card := by
  classical
  have sub : A ∩ A.map e.symm.toEmbedding = aligned A e := by
    ext u
    simp [aligned]
  have h := card_union_add_card_inter A (A.map e.symm.toEmbedding)
  have le := card_le_univ (A ∪ A.map e.symm.toEmbedding)
  rw [sub,card_map] at h
  omega

/-- Removing one translated diagonal from a set of allowed residue pairs
costs at least the uniform proportion up to the square of its complement. -/
theorem local_bound (A : Finset α) (e : α ≃ α) :
    (Fintype.card α : ℤ) * (pairs A e).card ≤
      ((Fintype.card α : ℤ)-1) * (A.card:ℤ)^2 + ((Fintype.card α:ℤ)-A.card)^2 := by
  have eq : ((pairs A e).card:ℤ) + (aligned A e).card = (A.card:ℤ)^2 := by
    exact_mod_cast excluded_pairs A e
  have low : 2*(A.card:ℤ) ≤ Fintype.card α + ((aligned A e).card:ℤ) := by
    exact_mod_cast overlap A e
  nlinarith [mul_le_mul_of_nonneg_left low (show (0:ℤ) ≤ Fintype.card α by positivity)]

end PairesResidus687
#print axioms PairesResidus687.excluded_pairs
#print axioms PairesResidus687.overlap
#print axioms PairesResidus687.local_bound
