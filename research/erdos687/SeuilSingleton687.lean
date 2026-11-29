import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

namespace SeuilSingleton687
open Finset

def volume (P : Finset ℕ) (D : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, ((D p).card:ℚ)/p

def threshold (P : Finset ℕ) : ℚ :=
  ∏ p ∈ P, ((p-1:ℕ):ℚ)/p

theorem missing (P : Finset ℕ) (D : ℕ → Finset ℕ) (n : ℕ)
    (pos : ∀ p ∈ P, 0<p) (valid : ∀ p ∈ P, D p ⊆ range p)
    (blocked : ∀ p ∈ P, n%p ∉ D p) : volume P D ≤ threshold P := by
  unfold volume threshold
  apply prod_le_prod₀ (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro p hp
  have inside : D p ⊆ (range p).erase (n%p) := by
    intro r hr
    exact mem_erase.mpr ⟨fun h => blocked p hp (h ▸ hr),valid p hp hr⟩
  have h := card_le_card inside
  rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt n (pos p hp))),card_range] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem attainment (P : Finset ℕ) (n : ℕ) (pos : ∀ p ∈ P, 0<p) :
    let D (p : ℕ) := (range p).erase (n%p)
    volume P D = threshold P ∧ ∀ p ∈ P, n%p ∉ D p := by
  constructor
  · apply prod_congr rfl
    intro p hp
    rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt n (pos p hp))),card_range]
  · intro p _
    simp

end SeuilSingleton687
#print axioms SeuilSingleton687.missing
#print axioms SeuilSingleton687.attainment
