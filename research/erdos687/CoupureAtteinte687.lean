import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace CoupureAtteinte687
open Finset

/-- In the planted configuration, a site (i,j) has old owner i and
new owner j. Its exact uncovered cut is a Cartesian product. -/
theorem exact_cut (P J : Finset ℕ) (sub : J ⊆ P) :
    ((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ e.1 ∈ J ∧ e.2 ∉ J).card =
      J.card * (P.card - J.card) := by
  have eqn : (P ×ˢ P).filter (fun e => e.1 ≠ e.2 ∧ e.1 ∈ J ∧ e.2 ∉ J) =
      J ×ˢ (P \ J) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_product,mem_sdiff]
    constructor
    · rintro ⟨⟨_,hj⟩,_,hi,hout⟩
      exact ⟨hi,hj,hout⟩
    · rintro ⟨hi,hj,hout⟩
      exact ⟨⟨sub hi,hj⟩,fun h => hout (h ▸ hi),hi,hout⟩
  rw [eqn,card_product,card_sdiff_of_subset sub]

/-- The arithmetic choice v = p*k lies in the new row K mod q
when K = (p-q)*k. Negative displacements are allowed. -/
theorem factor (p q k K : ℤ) (h : K=(p-q)*k) : p*k-K=q*k := by
  rw [h]
  ring

end CoupureAtteinte687

#print axioms CoupureAtteinte687.exact_cut
#print axioms CoupureAtteinte687.factor
