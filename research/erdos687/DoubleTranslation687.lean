import TranslationBandes687
import InverseNatif687

namespace DoubleTranslation687
open Finset TranslationBandes687

/-- Two anchors can make many distinct survivors lie in both prime bands. -/
theorem overlap {H : ℕ} {S P Q : Finset ℕ} (hH : 0 < H)
    (inside : ∀ n ∈ S, n ≤ H)
    (pp : ∀ p ∈ P, 0 < p) (sp : separated H P)
    (pq : ∀ q ∈ Q, 0 < q) (sq : separated H Q) :
    ∃ a ∈ anchors H, ∃ b ∈ anchors H,
      S.card*weight H P*weight H Q ≤ H^2*(covered (covered S P a) Q b).card := by
  obtain ⟨a,ha,pa⟩ := packing hH inside pp sp
  have sub : covered S P a ⊆ S := filter_subset _ _
  obtain ⟨b,hb,pb⟩ := packing hH (fun n hn => inside n (sub hn)) pq sq
  refine ⟨a,ha,b,hb,?_⟩
  calc
    _ ≤ H*(covered S P a).card*weight H Q := Nat.mul_le_mul_right _ pa
    _ = H*((covered S P a).card*weight H Q) := Nat.mul_assoc _ _ _
    _ ≤ H*(H*(covered (covered S P a) Q b).card) := Nat.mul_le_mul_left H pb
    _ = _ := by ring

/-- A disjoint block of reserve primes can deal with all the leftovers. -/
theorem completion {H : ℕ} {S P R : Finset ℕ} (hH : 0 < H)
    (inside : ∀ n ∈ S, n ≤ H) (pos : ∀ p ∈ P, 0 < p) (sep : separated H P)
    (apart : Disjoint P R)
    (budget : H*S.card < S.card*weight H P + H*(R.card+1)) :
    Extension687.Completes S (P ∪ R) := by
  obtain ⟨a,ha,hit⟩ := packing hH inside pos sep
  let C := covered S P a
  have sub : C ⊆ S := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  have left : (S \ C).card ≤ R.card := by
    by_contra! bad
    have large := Nat.mul_le_mul_left H (show R.card+1 ≤ (S \ C).card by omega)
    have eq := congrArg (H*·) count
    rw [Nat.mul_add] at eq
    change S.card*weight H P ≤ H*C.card at hit
    omega
  obtain ⟨f,hf⟩ := Extension687.completes_of_card left
  refine ⟨fun p => if p ∈ P then a else f p,?_⟩
  intro n hn
  by_cases hc : n ∈ C
  · obtain ⟨p,hp,eq⟩ := (mem_filter.mp hc).2
    exact ⟨p,mem_union_left _ hp,by simpa [hp] using eq⟩
  · obtain ⟨r,hr,eq⟩ := hf n (mem_sdiff.mpr ⟨hn,hc⟩)
    have notP : r ∉ P := fun hp => disjoint_left.mp apart hp hr
    exact ⟨r,mem_union_right _ hr,by simpa [notP] using eq⟩

end DoubleTranslation687

#print axioms DoubleTranslation687.overlap
#print axioms DoubleTranslation687.completion
