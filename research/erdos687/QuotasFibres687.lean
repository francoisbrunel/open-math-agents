import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

namespace QuotasFibres687
open Finset

/-- A quota of distinct representatives in each chosen residue class
is achievable precisely when every union meets its sum of quotas. -/
theorem hall {ι α : Type*} [Fintype ι] [DecidableEq α]
    (E : ι → Finset α) (q : ι → ℕ) :
    (∀ A : Finset ι, ∑ i ∈ A, q i ≤ (A.biUnion E).card) ↔
    ∃ f : (Σ i, Fin (q i)) → α, Function.Injective f ∧ ∀ s, f s ∈ E s.1 := by
  classical
  constructor
  · intro unions
    apply (all_card_le_biUnion_card_iff_existsInjective' (fun s : (Σ i, Fin (q i)) => E s.1)).mp
    intro X
    let A := X.image Sigma.fst
    have sub : X ⊆ A.sigma (fun i => (univ : Finset (Fin (q i)))) := by
      intro s hs
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
    have eq : A.biUnion E = X.biUnion (fun s => E s.1) := by
      ext a
      constructor
      · intro ha
        obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
        exact mem_biUnion.mpr ⟨s,hs,h⟩
      · intro ha
        obtain ⟨s,hs,h⟩ := mem_biUnion.mp ha
        exact mem_biUnion.mpr ⟨s.1,mem_image_of_mem _ hs,h⟩
    rw [← eq]
    apply le_trans _ (unions A)
    simpa [card_sigma] using card_le_card sub
  · rintro ⟨f,inj,valid⟩ A
    let X := A.sigma (fun i => (univ : Finset (Fin (q i))))
    have sub : X.image f ⊆ A.biUnion E := by
      intro v hv
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨s.1,(mem_sigma.mp hs).1,valid s⟩
    simpa [X,card_image_of_injective _ inj,card_sigma] using card_le_card sub

/-- Distinct late prime classes intersect in at most one interval
point, so the lost mass in any union is at most one per pair. -/
theorem linear_union {ι α : Type*} [DecidableEq α] (A : Finset ι) (E : ι → Finset α)
    (linear : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (E p ∩ E q).card ≤ 1) :
    ∑ p ∈ A, (E p).card ≤ (A.biUnion E).card + A.card.choose 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have old := ih (fun i hi j hj h => linear i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) h)
    have cap : (E p ∩ A.biUnion E).card ≤ A.card := by
      have sub : E p ∩ A.biUnion E ⊆ A.biUnion (fun q => E p ∩ E q) := by
        intro n hn
        obtain ⟨h,hu⟩ := mem_inter.mp hn
        obtain ⟨q,hq,h2⟩ := mem_biUnion.mp hu
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨h,h2⟩⟩
      calc
        _ ≤ _ := card_le_card sub
        _ ≤ ∑ q ∈ A, (E p ∩ E q).card := card_biUnion_le
        _ ≤ ∑ _q ∈ A, 1 := sum_le_sum fun q hq =>
          linear p (mem_insert_self ..) q (mem_insert_of_mem hq) (fun e => hp (e ▸ hq))
        _ = _ := by simp
    have size := card_union_add_card_inter (E p) (A.biUnion E)
    rw [sum_insert hp,biUnion_insert,card_insert_of_notMem hp]
    have pascal : (A.card+1).choose 2 = A.card + A.card.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ A.card 1
    omega

end QuotasFibres687
#print axioms QuotasFibres687.hall
#print axioms QuotasFibres687.linear_union
