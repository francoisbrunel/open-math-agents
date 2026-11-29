import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

namespace SommeDiviseursAmortie687
open Finset

def localSum (P : Finset ℕ) (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ S ∈ (P.filter (fun p => p∣n)).powerset, g S.card

def divisorSum (P : Finset ℕ) (g : ℕ → ℚ) (L : ℕ) : ℚ :=
  ∑ S ∈ P.powerset, g S.card*(↑(L/(∏ p ∈ S, p)):ℚ)

theorem binomial (P : Finset ℕ) (g : ℕ → ℚ) (n : ℕ) :
    let j := (P.filter fun p => p∣n).card
    localSum P g n = ∑ s ∈ range (j+1), g s*(j.choose s:ℚ) := by
  unfold localSum
  rw [sum_powerset_apply_card]
  simp [nsmul_eq_mul,mul_comm]

theorem expand (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (g : ℕ → ℚ) (n : ℕ) :
    localSum P g n =
      ∑ S ∈ P.powerset, if (∏ p ∈ S, p)∣n then g S.card else 0 := by
  classical
  rw [← sum_filter]
  unfold localSum
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [mem_powerset,mem_filter]
  constructor
  · intro h
    have inP : S⊆P := fun _ hp => (mem_filter.mp (h hp)).1
    exact ⟨inP,prod_primes_dvd n (fun p hp => (pr p (inP hp)).prime)
      (fun p hp => (mem_filter.mp (h hp)).2)⟩
  · rintro ⟨inP,div⟩ p hp
    exact mem_filter.mpr ⟨inP hp,(dvd_prod_of_mem id hp).trans div⟩

theorem prefixSum (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (g : ℕ → ℚ) (L : ℕ) :
    (∑ j ∈ range L, localSum P g (j+1))=divisorSum P g L := by
  simp_rw [expand P pr g]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,sum_const,Nat.card_multiples]
  simp [mul_comm]

theorem window (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (g : ℕ → ℚ) (B H : ℕ) :
    (∑ j ∈ range H, localSum P g (B+j+1)) =
      divisorSum P g (B+H)-divisorSum P g B := by
  have h := prefixSum P pr g (B+H)
  rw [sum_range_add,prefixSum P pr g B] at h
  linarith

end SommeDiviseursAmortie687
#print axioms SommeDiviseursAmortie687.binomial
#print axioms SommeDiviseursAmortie687.window
