import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace CapaciteBandeEtroite687
open Finset

def row (S : Finset ℕ) (p r : ℕ) := S.filter (fun n => n%p=r%p)
def captured (S P : Finset ℕ) (a : ℕ → ℕ) := P.biUnion (fun p => row S p (a p))

/-- For a separated band of primes, zero residues attain the sum of
their individual counts. Thus uniform estimates for row sizes bound
optimal adaptive coverage on both sides, even for a vanishing band. -/
theorem envelope (S P : Finset ℕ) (H : ℕ) (lo hi : ℕ → ℝ)
    (inside : ∀ n ∈ S, 0<n ∧ n≤H)
    (sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.Coprime q ∧ H<p*q)
    (low : ∀ p ∈ P, lo p ≤ ((row S p 0).card : ℝ))
    (high : ∀ p ∈ P, ∀ r, ((row S p r).card : ℝ) ≤ hi p) :
    (∑ p ∈ P, lo p) ≤ ((captured S P (fun _ => 0)).card : ℝ) ∧
    ∀ a, ((captured S P a).card : ℝ) ≤ ∑ p ∈ P, hi p := by
  have dis : (P : Set ℕ).PairwiseDisjoint (fun p => row S p 0) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro n hn hm
    have hs := inside n (mem_filter.mp hn).1
    have a : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using (mem_filter.mp hn).2)
    have b : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using (mem_filter.mp hm).2)
    have ⟨cop,limit⟩ := sep p hp q hq ne
    exact limit.not_ge ((Nat.le_of_dvd hs.1 (cop.mul_dvd_of_dvd_of_dvd a b)).trans hs.2)
  constructor
  · unfold captured
    rw [card_biUnion dis,Nat.cast_sum]
    exact sum_le_sum low
  · intro a
    have union : (captured S P a).card ≤ ∑ p ∈ P, (row S p (a p)).card := card_biUnion_le
    calc
      _ ≤ ∑ p ∈ P, ((row S p (a p)).card : ℝ) := by exact_mod_cast union
      _ ≤ _ := sum_le_sum fun p hp => high p hp (a p)

end CapaciteBandeEtroite687
#print axioms CapaciteBandeEtroite687.envelope
