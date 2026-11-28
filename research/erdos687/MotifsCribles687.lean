import MotifCommun687

namespace MotifsCribles687
open Finset

/-- Count patterns by an omitted residue vector and then by their
positions among the survivors for that vector. -/
theorem pattern_count {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (patterns : Finset (Finset α)) (codes : Finset ι) (allowed : ι → Finset α)
    {j K : ℕ}
    (classify : ∀ D ∈ patterns, ∃ i ∈ codes, D ⊆ allowed i ∧ D.card = j)
    (cap : ∀ i ∈ codes, (allowed i).card.choose j ≤ K) :
    patterns.card ≤ codes.card * K := by
  have sub : patterns ⊆ codes.biUnion (fun i => (allowed i).powersetCard j) := by
    intro D hD
    obtain ⟨i, hi, sub, size⟩ := classify D hD
    exact mem_biUnion.mpr ⟨i, hi, mem_powersetCard.mpr ⟨sub, size⟩⟩
  calc
    patterns.card ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ codes, ((allowed i).powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _i ∈ codes, K := sum_le_sum (fun i hi => by
      simpa only [card_powersetCard] using cap i hi)
    _ = _ := by simp

/-- A prescribed class of possible patterns replaces all binomially
many subsets when counting the cells containing a common pattern. -/
theorem repeated {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cells : Finset ι) (patterns : Finset (Finset α)) (points : ι → Finset α)
    (pick : ι → Finset α) {t : ℕ}
    (legal : ∀ i ∈ cells, pick i ∈ patterns)
    (inside : ∀ i ∈ cells, pick i ⊆ points i)
    (many : patterns.card * t < cells.card) :
    ∃ D ∈ patterns, t < (cells.filter fun i => D ⊆ points i).card := by
  classical
  obtain ⟨D, hD, freq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := pick) legal many
  refine ⟨D, hD, freq.trans_le (card_le_card ?_)⟩
  intro i hi
  obtain ⟨h, eq⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h, eq ▸ inside i h⟩

end MotifsCribles687
#print axioms MotifsCribles687.pattern_count
#print axioms MotifsCribles687.repeated
