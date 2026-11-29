import DroitesTerminales687

namespace EscalierTerminal687
open Finset

/-- A decreasing staircase needs a separate positive-slope row for every
site, even if several sites have the same horizontal or vertical coordinate. -/
theorem obstruction (S : Finset (ℤ×ℤ)) (D : Finset ℤ) (X : ℤ)
    (positive : ∀ d∈D, 0<d)
    (rectangle : ∀ a∈S, ∀ d∈D, 0≤a.2-a.1*d ∧ a.2-a.1*d<X+d)
    (decreasing : ∀ a∈S, ∀ b∈S, a.1<b.1 → b.2≤a.2)
    (c : ℤ → ℤ)
    (covers : ∀ a∈S, ∃ d∈D, a.1*X+a.2 ≡ c d [ZMOD X+d]) :
    S.card≤D.card := by
  classical
  choose label allowed hit using fun a : S => covers a a.property
  let f (a : ℤ×ℤ) := if h : a∈S then label ⟨a,h⟩ else 0
  have belongs (a) (ha : a∈S) : f a∈D := by simpa [f,ha] using allowed ⟨a,ha⟩
  have covered (a) (ha : a∈S) : a.1*X+a.2 ≡ c (f a) [ZMOD X+f a] := by
    simpa [f,ha] using hit ⟨a,ha⟩
  apply card_le_card_of_injOn f belongs
  intro a ha b hb same
  have hd := belongs b hb
  have eqn := covered a ha
  rw [same] at eqn
  obtain ⟨la,ra⟩ := rectangle a ha (f b) hd
  obtain ⟨lb,rb⟩ := rectangle b hb (f b) hd
  have line := (DroitesTerminales687.same_line la ra lb rb).mp (eqn.trans (covered b hb).symm)
  have pos := positive _ hd
  have equal : a.1=b.1 := by
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · have := decreasing a ha b hb h
      have := mul_lt_mul_of_pos_right h pos
      omega
    · exact h
    · have := decreasing b hb a ha h
      have := mul_lt_mul_of_pos_right h pos
      omega
  apply Prod.ext equal
  rw [equal] at line
  omega

end EscalierTerminal687
#print axioms EscalierTerminal687.obstruction
