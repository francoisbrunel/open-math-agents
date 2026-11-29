import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace DiviseursDesEcarts687
open Finset

/-- A known divisor of a difference prevents a larger coprime prime
from being used twice when their product exceeds the difference. -/
theorem separates {p r n m : ℕ} (lt : n < m) (unit : r.Coprime p)
    (known : r ∣ m-n) (short : m-n < r*p) : ¬ n ≡ m [MOD p] := by
  intro collision
  have dp := (Nat.modEq_iff_dvd' lt.le).mp collision
  have both := unit.mul_dvd_of_dvd_of_dvd known dp
  exact short.not_ge (Nat.le_of_dvd (by omega) both)

/-- Count distinct terminal labels, allowing a different auxiliary
divisor for every pair of target sites. -/
theorem distinct_labels (S P : Finset ℕ) (a : ℕ → ℕ)
    (witness : ∀ n ∈ S, ∀ m ∈ S, n < m → ∀ p ∈ P,
      ∃ r, r.Coprime p ∧ r ∣ m-n ∧ m-n < r*p)
    (cover : ∀ n ∈ S, ∃ p ∈ P, n ≡ a p [MOD p]) : S.card ≤ P.card := by
  classical
  choose f good using fun n : ↥S => cover n.val n.property
  let owner (n : ↥S) : ↥P := ⟨f n,(good n).1⟩
  have injective : Function.Injective owner := by
    intro n m eq
    have same : f n = f m := congrArg Subtype.val eq
    have near : n.val ≡ m.val [MOD f n] :=
      (good n).2.trans (by simpa only [same] using (good m).2.symm)
    apply Subtype.ext
    rcases lt_trichotomy n.val m.val with lt | equal | gt
    · obtain ⟨r,u,d,h⟩ := witness _ n.property _ m.property lt _ (good n).1
      exact (separates lt u d h near).elim
    · exact equal
    · obtain ⟨r,u,d,h⟩ := witness _ m.property _ n.property gt _ (good n).1
      exact (separates gt u d h near.symm).elim
  simpa using Fintype.card_le_of_injective owner injective

end DiviseursDesEcarts687
#print axioms DiviseursDesEcarts687.separates
#print axioms DiviseursDesEcarts687.distinct_labels
