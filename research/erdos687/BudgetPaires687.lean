import ComposantesTardives687

namespace BudgetPaires687
open Finset ComposantesTardives687

theorem representative {T : Finset ℕ} (live : T.Nonempty) (p a : ℕ) :
    ∃ n∈T, row T p a⊆row T p n := by
  by_cases h : (row T p a).Nonempty
  · obtain ⟨n,hn⟩ := h
    obtain ⟨inT,hit⟩ := mem_filter.mp hn
    refine ⟨n,inT,fun j hj => ?_⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans hit.symm⟩
  · obtain ⟨n,hn⟩ := live
    exact ⟨n,hn,by simp [not_nonempty_iff_eq_empty.mp h]⟩

/-- Each designated pair of distinct labels pays its joint capacity,
even when the largest two separate row counts cannot be attained disjointly. -/
theorem total (D : Finset (ℕ×ℕ)) (T : Finset ℕ) (live : T.Nonempty)
    (cap : ℕ×ℕ → ℕ)
    (atlas : ∀ d∈D, ∀ m∈T, ∀ n∈T, (row T d.1 m ∪ row T d.2 n).card≤cap d)
    (a : ℕ → ℕ) :
    (D.biUnion fun d => row T d.1 (a d.1) ∪ row T d.2 (a d.2)).card≤∑ d∈D,cap d := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro d hd
  obtain ⟨m,hm,sub⟩ := representative live d.1 (a d.1)
  obtain ⟨n,hn,sub'⟩ := representative live d.2 (a d.2)
  exact (card_le_card (union_subset_union sub sub')).trans (atlas d hd m hm n hn)

end BudgetPaires687
#print axioms BudgetPaires687.total
