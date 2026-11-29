import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

namespace DifferencesMotifs687
open Finset

def gap (a b : ℕ) := if a≤b then b-a else a-b
def discriminant (S : Finset ℕ) := ∏ t ∈ S.offDiag, gap t.1 t.2
def residues (S : Finset ℕ) (p : ℕ) := S.image (fun n => n%p)

theorem positive (S : Finset ℕ) : 0 < discriminant S := by
  apply prod_pos
  intro t ht
  have ne := (mem_offDiag.mp ht).2.2
  unfold gap
  split <;> omega

theorem diameter (S : Finset ℕ) (H : ℕ)
    (span : ∀ a ∈ S, ∀ b ∈ S, gap a b ≤ H) :
    discriminant S ≤ H^S.offDiag.card := by
  calc
    _ ≤ ∏ _t ∈ S.offDiag, H := prod_le_prod fun t ht =>
      span _ (mem_offDiag.mp ht).1 _ (mem_offDiag.mp ht).2.1
    _ = _ := by simp

theorem collision (S : Finset ℕ) (p : ℕ) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ne : a≠b) (hit : a ≡ b [MOD p]) : p ∣ discriminant S := by
  have factor : p ∣ gap a b := by
    by_cases h : a≤b
    · simpa [gap,h] using (Nat.modEq_iff_dvd' h).mp hit
    · simpa [gap,h] using (Nat.modEq_iff_dvd' (by omega : b≤a)).mp hit.symm
  have mem : (a,b) ∈ S.offDiag := mem_offDiag.mpr ⟨ha,hb,ne⟩
  exact factor.trans (dvd_prod_of_mem (fun t : ℕ × ℕ => gap t.1 t.2) mem)

theorem full_card (S : Finset ℕ) (p : ℕ) (good : ¬ p ∣ discriminant S) :
    (residues S p).card = S.card := by
  apply card_image_of_injOn
  intro a ha b hb eq
  by_contra ne
  exact good (collision S p ha hb ne eq)

theorem allowed_bound (S P : Finset ℕ) (nonempty : S.Nonempty) :
    (∏ p ∈ P, (p-(residues S p).card)) ≤
      (∏ p ∈ P with p ∣ discriminant S, (p-1)) *
      (∏ p ∈ P with ¬p ∣ discriminant S, (p-S.card)) := by
  classical
  rw [←prod_filter_mul_prod_filter_not P (fun p => p ∣ discriminant S)
    (fun p => p-(residues S p).card)]
  apply Nat.mul_le_mul
  · apply prod_le_prod
    intro p _
    exact Nat.sub_le_sub_left (card_pos.mpr (nonempty.image _)) _
  · apply le_of_eq
    apply prod_congr rfl
    intro p hp
    rw [full_card S p (mem_filter.mp hp).2]

def progression (K W : ℕ) := (range K).image fun j => W*j

theorem one_class (K W p : ℕ) (positiveK : 0<K) (factor : p ∣ W) :
    residues (progression K W) p = {0} := by
  ext a
  constructor
  · intro h
    obtain ⟨_,hx,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (Nat.mod_eq_zero_of_dvd (factor.trans (dvd_mul_right W j)))
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨0,mem_image.mpr ⟨0,mem_range.mpr positiveK,by simp⟩,by simp⟩

theorem separate_classes (K W p : ℕ) (unit : p.Coprime W) (below : K≤p) :
    (residues (progression K W) p).card = K := by
  have eq : residues (progression K W) p = (range K).image (fun j => (W*j)%p) := by
    simp [residues,progression,image_image,Function.comp_def]
  rw [eq,card_image_of_injOn,card_range]
  intro a ha b hb hit
  have h := Nat.ModEq.cancel_left_of_coprime unit (show W*a ≡ W*b [MOD p] from hit)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le below),
    Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le below)] using h

end DifferencesMotifs687
#print axioms DifferencesMotifs687.positive
#print axioms DifferencesMotifs687.diameter
#print axioms DifferencesMotifs687.collision
#print axioms DifferencesMotifs687.full_card
#print axioms DifferencesMotifs687.allowed_bound
#print axioms DifferencesMotifs687.one_class
#print axioms DifferencesMotifs687.separate_classes
