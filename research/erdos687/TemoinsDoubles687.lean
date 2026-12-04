import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TemoinsDoubles687
open Finset

/-- Every distinct witness that still has two owners pays for one
unit of overcount in an otherwise arbitrary residue assignment. -/
theorem intact (P T : Finset ℕ) (row : ℕ → Finset ℕ)
    (twice : ∀ n∈T, ∃ p∈P, ∃ q∈P, p≠q ∧ n∈row p ∧ n∈row q) :
    (P.biUnion row).card + T.card ≤ ∑ p ∈ P, (row p).card := by
  classical
  let U := P.biUnion row
  let owners (n : ℕ) := P.filter (fun p => n∈row p)
  have inU (p) (hp : p∈P) : row p ⊆ U := fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩
  have sub : T ⊆ U := by
    intro n hn
    obtain ⟨p,hp,_,_,_,hit,_⟩ := twice n hn
    exact inU p hp hit
  have units (n) (hn : n∈U) : 1 + (if n∈T then 1 else 0) ≤ (owners n).card := by
    by_cases h : n∈T
    · obtain ⟨p,hp,q,hq,ne,hit,hit'⟩ := twice n h
      have two : ({p,q} : Finset ℕ) ⊆ owners n := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_filter.mpr ⟨hp,hit⟩
        · obtain rfl := mem_singleton.mp hv
          exact mem_filter.mpr ⟨hq,hit'⟩
      simpa [h,ne] using card_le_card two
    · obtain ⟨p,hp,hit⟩ := mem_biUnion.mp hn
      simpa [h] using (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hit⟩⟩ : 0 < (owners n).card)
  have count (n) : (owners n).card = ∑ p ∈ P, if n∈row p then 1 else 0 := by
    simp [owners, ← sum_filter]
  have each (p) (hp : p∈P) : (∑ n ∈ U, if n∈row p then 1 else 0) = (row p).card := by
    rw [← sum_filter]
    have eqn : U.filter (·∈row p) = row p := by
      ext n
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inU p hp h,h⟩⟩
    simp [eqn]
  have eqT : U.filter (·∈T) = T := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  have bound := sum_le_sum units
  simp_rw [count] at bound
  rw [sum_comm (s:=U) (t:=P)] at bound
  rw [sum_congr rfl each] at bound
  simpa [sum_add_distrib,← sum_filter,eqT,U] using bound

end TemoinsDoubles687
#print axioms TemoinsDoubles687.intact
