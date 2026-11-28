import Mathlib.Tactic

namespace BudgetReference687
open Finset

/-- All points surviving the reference sieve outside the replacement
and late rows still survive the new sieve. Row caps may vary by prime. -/
theorem remaining {ι α : Type*} [DecidableEq α] (S T : Finset α)
    (P : Finset ι) (row : ι → Finset α) (cap : ι → ℝ)
    (survives : S \ P.biUnion row ⊆ T)
    (bounds : ∀ p ∈ P, ((row p).card : ℝ) ≤ cap p) :
    (S.card : ℝ) - ∑ p ∈ P, cap p ≤ T.card := by
  classical
  have union : ((P.biUnion row).card : ℝ) ≤ ∑ p ∈ P, cap p := by
    calc
      _ ≤ ((∑ p ∈ P, (row p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ P, ((row p).card : ℝ) := by simp
      _ ≤ _ := sum_le_sum bounds
  have cover : S ⊆ T ∪ P.biUnion row := by
    intro n hn
    by_cases hit : n ∈ P.biUnion row
    · exact mem_union_right _ hit
    · exact mem_union_left _ (survives (mem_sdiff.mpr ⟨hn,hit⟩))
  have h : S.card ≤ T.card + (P.biUnion row).card :=
    (card_le_card cover).trans (card_union_le _ _)
  have hr : (S.card : ℝ) ≤ T.card + (P.biUnion row).card := by exact_mod_cast h
  linarith

/-- Optimizing even after observing the reference vector only incurs
the harmonic cost of the changed long rows and the total short-row cost. -/
theorem cover_cost {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset α) (changed late : Finset ι) (row : ι → Finset α)
    (weight cap : ι → ℝ) (scale : ℝ) (dis : Disjoint changed late)
    (full : S ⊆ (changed ∪ late).biUnion row)
    (ch : ∀ p ∈ changed, ((row p).card : ℝ) ≤ scale * weight p)
    (la : ∀ p ∈ late, ((row p).card : ℝ) ≤ cap p) :
    (S.card : ℝ) ≤ scale * (∑ p ∈ changed, weight p) + ∑ p ∈ late, cap p := by
  classical
  let c (p : ι) := if p ∈ changed then scale * weight p else cap p
  have bounds : ∀ p ∈ changed ∪ late, ((row p).card : ℝ) ≤ c p := by
    intro p hp
    by_cases h : p ∈ changed
    · simpa [c,h] using ch p h
    · simpa [c,h] using la p ((mem_union.mp hp).resolve_left h)
  have h := remaining S ∅ (changed ∪ late) row c
    (by simp [sdiff_eq_empty_iff_subset.mpr full]) bounds
  have a : ∑ p ∈ changed, c p = scale * ∑ p ∈ changed, weight p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p hp => by simp [c,hp])
  have b : ∑ p ∈ late, c p = ∑ p ∈ late, cap p :=
    sum_congr rfl (fun p hp => by simp [c,show p ∉ changed from fun h => disjoint_left.mp dis h hp])
  rw [sum_union dis,a,b] at h
  simpa using (sub_nonpos.mp (by simpa using h))

end BudgetReference687
#print axioms BudgetReference687.remaining
#print axioms BudgetReference687.cover_cost
