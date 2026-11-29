import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace TranslationDiviseurs687
open Finset

/-- One translation works simultaneously at every site and every prime;
it is bounded by the actual period. -/
theorem weight_coordinates (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (a : ℕ → ℕ) :
    ∃ B < ∏ p ∈ P, p, ∀ n p, p∈P → (p∣B+n ↔ n%p=a p%p) := by
  classical
  let r (p : ℕ) := p-(a p%p)
  have nz : ∀ p ∈ P, p≠0 := fun p hp => (pr p hp).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq ne => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne
  let B := Nat.chineseRemainderOfFinset r id P nz cop
  refine ⟨B.val,Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop,?_⟩
  intro n p hp
  have shift := (B.2 p hp).add_right (a p%p)
  have sum : r p+(a p%p)=p := by
    dsimp [r]
    exact Nat.sub_add_cancel (Nat.mod_lt _ (pr p hp).pos).le
  have hit : B.val+a p%p ≡ 0 [MOD p] := by simpa [Nat.ModEq,sum] using shift
  have red : a p%p ≡ a p [MOD p] := by simp [Nat.ModEq]
  constructor
  · intro h
    have eq := ((Nat.modEq_zero_iff_dvd.mpr h).trans hit.symm).add_left_cancel' B.val
    exact (eq.trans red)
  · intro h
    have eq := ((show n ≡ a p [MOD p] from h).trans red.symm).add_left B.val
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans hit)

end TranslationDiviseurs687
#print axioms TranslationDiviseurs687.weight_coordinates
