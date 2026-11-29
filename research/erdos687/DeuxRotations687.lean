import RotationLocale687

namespace DeuxRotations687
open Finset

def sift (S P : Finset ℕ) (a : ℕ → ℕ) := S.filter fun n => ∀ p∈P,n%p≠a p%p

/-- Exact predicate on the original indices after composing the two
window permutations in their prescribed order. -/
theorem composition (I A B C : Finset ℕ) (a : ℕ → ℕ) (f g : ℕ ≃ ℕ) :
    sift ((sift ((sift I A a).image f) B a).image g) C a =
      (I.filter (fun n => (∀ p∈A,n%p≠a p%p) ∧
        (∀ p∈B,f n%p≠a p%p) ∧ (∀ p∈C,g (f n)%p≠a p%p))).image (g ∘ f) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨img,lc⟩ := mem_filter.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp img
    obtain ⟨prev,mb⟩ := mem_filter.mp hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp prev
    obtain ⟨inside,sa⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨n,mem_filter.mpr ⟨inside,sa,mb,lc⟩,rfl⟩
  · intro ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,sa,mb,lc⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr
      ⟨n,mem_filter.mpr ⟨hi,sa⟩,rfl⟩,mb⟩,rfl⟩,lc⟩

/-- An upper bound for the original Y requires a lower bound on the
undeformed survivor stock. This inequality quantifies the loss on
undoing the rotations for the same assignment. -/
theorem transport_loss (ordinary rotated : Finset ℕ) (v : ℕ)
    (many : v≤rotated.card) :
    v≤ordinary.card+(rotated\ordinary).card := by
  have sub : rotated∩ordinary⊆ordinary := inter_subset_right
  have sp := card_sdiff_add_card_inter rotated ordinary
  have small := card_le_card sub
  omega

end DeuxRotations687
#print axioms DeuxRotations687.composition
#print axioms DeuxRotations687.transport_loss
