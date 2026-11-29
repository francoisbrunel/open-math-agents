import Mathlib.Tactic

namespace FractionProtegee687
open Finset

def cells (D : Finset ℕ) (p : ℕ) :=
  (range p).filter fun r => ∀ d ∈ D, d%p ≠ r

noncomputable def uniform (D : Finset ℕ) (p r : ℕ) : ℝ :=
  if r ∈ cells D p then 1 / ((cells D p).card:ℝ) else 0

theorem total (D : Finset ℕ) (p : ℕ) (ok : (cells D p).Nonempty) :
    ∑ r ∈ range p, uniform D p r = 1 := by
  have sub : cells D p ⊆ range p := filter_subset _ _
  have pos : (0:ℝ) < (cells D p).card := by exact_mod_cast card_pos.mpr ok
  simp only [uniform, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
    sum_const, nsmul_eq_mul]
  field_simp

theorem mass (D P : Finset ℕ) (n : ℕ) (pos : ∀ p ∈ P, 0 < p) :
    (∑ p ∈ P.filter (fun p => ∀ d ∈ D, d%p≠n%p), (1:ℝ)/p) ≤
      ∑ p ∈ P, uniform D p (n%p) := by
  rw [sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases safe : ∀ d ∈ D, d%p≠n%p
  · have hit : n%p ∈ cells D p := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pos p hp)),safe⟩
    simp only [if_pos safe,uniform,if_pos hit]
    apply one_div_le_one_div_of_le
    · exact_mod_cast card_pos.mpr (show (cells D p).Nonempty from ⟨_,hit⟩)
    · exact_mod_cast (card_le_card (filter_subset _ (range p))).trans_eq (card_range p)
  · simp only [if_neg safe,uniform]
    split <;> positivity

end FractionProtegee687
#print axioms FractionProtegee687.total
#print axioms FractionProtegee687.mass
