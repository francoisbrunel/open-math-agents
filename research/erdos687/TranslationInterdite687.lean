import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

namespace TranslationInterdite687
open Finset

/-- A gap bound for Q puts an allowed index in every initial segment
starting at zero. This converts the interval convention exactly. -/
theorem escape {Q : Finset ℕ} {B : ℕ}
    (bound : ¬∃ r : ℕ → ℕ, ∀ n ∈ Icc 1 (B+1), ∃ q ∈ Q, n ≡ r q [MOD q])
    (c : ℕ → ℕ) : ∃ k ≤ B, ∀ q ∈ Q, ¬ k ≡ c q [MOD q] := by
  by_contra! h
  apply bound
  refine ⟨fun q => c q+1,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  obtain ⟨q,hq,hit⟩ := h (n-1) (by omega)
  exact ⟨q,hq,by simpa only [show n-1+1=n by omega] using hit.add_right 1⟩

/-- Along any prescribed integer progression of shifts, each coprime
modulus excludes at most one quotient class, even if the forbidden
profile was chosen after the original cover. -/
theorem along_progression {Q : Finset ℕ} {B M : ℕ}
    (unit : ∀ q ∈ Q, Nat.Coprime q M)
    (bound : ¬∃ r : ℕ → ℕ, ∀ n ∈ Icc 1 (B+1), ∃ q ∈ Q, n ≡ r q [MOD q])
    (t : ℕ) (a f : ℕ → ℕ) :
    ∃ k ≤ B, ∀ q ∈ Q, ¬ (t+M*k+f q) ≡ a q [MOD q] := by
  classical
  let bad (q k : ℕ) := (t+M*k+f q) ≡ a q [MOD q]
  let c (q : ℕ) := if h : ∃ j, bad q j then h.choose else 0
  obtain ⟨k,hk,avoid⟩ := escape bound c
  refine ⟨k,hk,?_⟩
  intro q hq hit
  have e : ∃ j, bad q j := ⟨k,hit⟩
  have rep : bad q (c q) := by simpa only [c,dif_pos e] using e.choose_spec
  have both : (t+M*k+f q) ≡ t+M*c q+f q [MOD q] := hit.trans rep.symm
  have product : M*k ≡ M*c q [MOD q] :=
    (both.add_right_cancel' (f q)).add_left_cancel' t
  exact avoid q hq (Nat.ModEq.cancel_left_of_coprime (unit q hq) product)

end TranslationInterdite687
#print axioms TranslationInterdite687.escape
#print axioms TranslationInterdite687.along_progression
