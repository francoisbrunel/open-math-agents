import CribleProtege687

namespace StockCentres687
open Finset

/-- Keep one rich population at once. Every one of its subsets
inherits a deterministic linear bound on the full erased-row cost. -/
theorem reservoir (U : Finset ℕ) (cost : ℕ → ℕ) (m : ℕ)
    (mean : (∑ c ∈ U, cost c) ≤ U.card*m) :
    ∃ G ⊆ U, U.card ≤ 2*G.card ∧
      ∀ D ⊆ G, (∑ c ∈ D, cost c) ≤ D.card*(2*m) := by
  let G := U.filter fun n => cost n ≤ 2*m
  have sub : G ⊆ U := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  refine ⟨G,sub,?_,?_⟩
  · have bound : (U\G).card*(2*m+1) ≤ U.card*m := calc
      _ = ∑ _n ∈ U\G, (2*m+1) := by simp
      _ ≤ ∑ n ∈ U\G, cost n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hu,out⟩ := mem_sdiff.mp hn
        have high : ¬ cost n ≤ 2*m := fun low => out (mem_filter.mpr ⟨hu,low⟩)
        omega
      _ ≤ ∑ n ∈ U, cost n := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
      _ ≤ _ := mean
    by_contra! bad
    have larger : G.card ≤ (U\G).card := by omega
    have positive : 0 < (U\G).card := by omega
    have product := Nat.mul_le_mul_right m larger
    have eqn : U.card*m = (U\G).card*m+G.card*m := by rw [← split, Nat.add_mul]
    nlinarith only [bound,positive,product,eqn]
  · intro D included
    calc
      _ ≤ ∑ _n ∈ D, (2*m) := sum_le_sum fun n hn => (mem_filter.mp (included hn)).2
      _ = _ := by simp

end StockCentres687
#print axioms StockCentres687.reservoir
