import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace TranslationBandes687
open Finset
open scoped BigOperators

def anchors (H : ℕ) := Ioc H (2*H)
def fiber (H n p : ℕ) := (anchors H).filter (fun a => n % p = a % p)
def masks (H n : ℕ) (P : Finset ℕ) := P.biUnion (fiber H n)
def covered (S P : Finset ℕ) (a : ℕ) := S.filter (fun n => ∃ p ∈ P, n%p=a%p)
def weight (H : ℕ) (P : Finset ℕ) := ∑ p ∈ P, H/p
def separated (H : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.Coprime q ∧ 2*H < p*q

theorem fiber_lower {H n p : ℕ} (hn : n ≤ H) (hp : 0 < p) :
    H/p ≤ (fiber H n p).card := by
  let f := fun k : ℕ => n + ((H-n)/p)*p+(k+1)*p
  have rem := Nat.mod_add_div (H-n) p
  have small := Nat.mod_lt (H-n) hp
  have cap := Nat.div_mul_le_self H p
  have inj : Function.Injective f := by
    intro i j eq
    dsimp [f] at eq
    have e := Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel eq)
    omega
  rw [← card_range (H/p)]
  apply card_le_card_of_injOn f _ inj.injOn
  intro k hk
  have hk' := mem_range.mp hk
  have le := Nat.mul_le_mul_right p (show k+1 ≤ H/p by omega)
  have pos := Nat.mul_le_mul_right p (show 1 ≤ k+1 by omega)
  simp only [one_mul] at pos
  rw [mul_comm p] at rem
  apply mem_filter.mpr
  constructor
  · apply mem_Ioc.mpr
    dsimp [f]
    omega
  · simp [f,Nat.add_mod]

theorem disjoint_at {H n : ℕ} {P : Finset ℕ} (sep : separated H P) (hn : n ≤ H) :
    (P:Set ℕ).PairwiseDisjoint (fiber H n) := by
  intro p hp q hq ne
  apply Finset.disjoint_left.mpr
  intro a ap aq
  obtain ⟨an,ap'⟩ := mem_filter.mp ap
  have aa := mem_Ioc.mp an
  obtain ⟨co,sz⟩ := sep p hp q hq ne
  have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨ap',(mem_filter.mp aq).2⟩
  change n%(p*q)=a%(p*q) at eq
  rw [Nat.mod_eq_of_lt (by omega : n < p*q),Nat.mod_eq_of_lt (by omega : a < p*q)] at eq
  omega

theorem masks_lower {H n : ℕ} {P : Finset ℕ} (hn : n ≤ H)
    (pos : ∀ p ∈ P, 0 < p) (sep : separated H P) :
    weight H P ≤ (masks H n P).card := by
  rw [masks,card_biUnion (disjoint_at sep hn)]
  exact sum_le_sum fun p hp => fiber_lower hn (pos p hp)

theorem average {H : ℕ} {S P : Finset ℕ} (inside : ∀ n ∈ S, n ≤ H)
    (pos : ∀ p ∈ P, 0 < p) (sep : separated H P) :
    S.card*weight H P ≤ ∑ a ∈ anchors H, (covered S P a).card := by
  classical
  have dual (n : ℕ) : masks H n P = (anchors H).filter (fun a => ∃ p ∈ P, n%p=a%p) := by
    ext a
    simp [masks,fiber]
    aesop
  simp only [covered,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ S, weight H P := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have h := masks_lower (inside n hn) pos sep
      simpa only [dual,card_filter] using h

theorem packing {H : ℕ} {S P : Finset ℕ} (hH : 0 < H) (inside : ∀ n ∈ S, n ≤ H)
    (pos : ∀ p ∈ P, 0 < p) (sep : separated H P) :
    ∃ a ∈ anchors H, S.card*weight H P ≤ H*(covered S P a).card := by
  classical
  have hn : (anchors H).Nonempty := ⟨H+1,mem_Ioc.mpr (by omega)⟩
  obtain ⟨a,ha,top⟩ := exists_max_image (anchors H) (fun a => (covered S P a).card) hn
  refine ⟨a,ha,(average inside pos sep).trans ?_⟩
  have h := sum_le_sum (fun b (hb : b ∈ anchors H) => top b hb)
  simpa [anchors,Nat.card_Ioc,show 2*H-H=H by omega] using h

end TranslationBandes687

#print axioms TranslationBandes687.disjoint_at
#print axioms TranslationBandes687.packing
