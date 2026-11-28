import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace PrefixePrescrit687
open Finset

def Covers (x H : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ n ∈ Icc 1 H, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]

/-- Prescribing any finite prime rows costs strictly less than their
product in interval length. The new cover still starts at one. -/
theorem prescribe (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (a f : ℕ → ℕ) {x H : ℕ} (covered : Covers x H a) :
    ∃ b : ℕ → ℕ, (∀ p ∈ P, b p = f p) ∧
      Covers x (H - ((∏ p ∈ P, p)-1)) b := by
  classical
  let r (p : ℕ) := a p+p-(f p%p)
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (pr p hp).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq ne => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne
  let T := Nat.chineseRemainderOfFinset r id P nz cop
  have small : (T : ℕ) < ∏ p ∈ P, p := Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop
  let b (p : ℕ) := if p ∈ P then f p else a p+p-((T:ℕ)%p)
  refine ⟨b,fun p hp => by simp [b,hp],?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  obtain ⟨p,hx,prime,hit⟩ := covered ((T:ℕ)+n) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have good : (T:ℕ)+b p ≡ a p [MOD p] := by
    by_cases hp : p ∈ P
    · have coord : (T:ℕ) ≡ r p [MOD p] := T.2 p hp
      have fr : f p ≡ f p%p [MOD p] := by simp [Nat.ModEq]
      have eqn : r p+f p%p=a p+p := by
        have := Nat.mod_lt (f p) prime.pos
        dsimp [r]; omega
      simpa [b,hp,eqn,Nat.ModEq] using coord.add fr
    · have coord : (T:ℕ) ≡ (T:ℕ)%p [MOD p] := by simp [Nat.ModEq]
      have eqn : (T:ℕ)%p + b p = a p+p := by
        have := Nat.mod_lt (T:ℕ) prime.pos
        simp only [b,if_neg hp]; omega
      simpa only [eqn,Nat.ModEq,Nat.add_mod_right] using coord.add_right (b p)
  exact ⟨p,hx,prime,(hit.trans good.symm).add_left_cancel' (T:ℕ)⟩

end PrefixePrescrit687
#print axioms PrefixePrescrit687.prescribe
