import ChoixProteges687
import ReparationProtegee687

namespace TestsProteges687
open Finset Distribution687

/-- Exact first moment over all early assignments which spare D. -/
theorem count (P D T : Finset ℕ) :
    (∑ a ∈ choices P D, (misses P T a).card) =
      ∑ n ∈ T, ∏ p ∈ P, (allowed (insert n D) p).card := by
  classical
  simp only [misses,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← card_filter,← avoidance]
  congr 1
  ext a
  simp only [choices,allowed,mem_filter,mem_univ,true_and,forall_mem_insert]
  constructor
  · rintro ⟨hd,h⟩ p
    exact ⟨h p,hd p⟩
  · intro h
    exact ⟨fun p => (h p).2,fun p => (h p).1⟩

/-- Count admissible prefixes, choose one with at most b uncovered test
sites and complete it while protecting D. All inputs are finite integers. -/
theorem cover (P Q D T : Finset ℕ) (b : ℕ) (dis : Disjoint P Q)
    (possible : (choices P D).Nonempty)
    (budget : (∑ n ∈ T, ∏ p ∈ P, (allowed (insert n D) p).card) ≤
      b * ∏ p ∈ P, (allowed D p).card)
    (reserve : ∀ n ∈ T, b ≤ (ReparationProtegee687.allowed Q D n).card)
    (safe : ∀ p ∈ Q, ∃ r : ℕ, ∀ d ∈ D, d%p≠r%p) :
    ∃ a : ℕ → ℕ, (∀ n ∈ T, ∃ p ∈ P ∪ Q, n%p=a p%p) ∧
      (∀ p ∈ P ∪ Q, ∀ d ∈ D, d%p≠a p%p) := by
  classical
  obtain ⟨a,ha,small⟩ := exists_min_image (choices P D) (fun a => (misses P T a).card) possible
  have bound : (misses P T a).card ≤ b := by
    have sum := sum_le_sum small
    rw [count] at sum
    simp only [sum_const,nsmul_eq_mul] at sum
    rw [← avoidance, Nat.mul_comm b] at budget
    have pos := card_pos.mpr possible
    nlinarith [sum.trans budget]
  obtain ⟨late,hit,avoid⟩ := ReparationProtegee687.finish (misses P T a) Q D
    (fun n hn => bound.trans (reserve n (mem_filter.mp hn).1)) safe
  let combined (p : ℕ) := if h : p∈P then (a ⟨p,h⟩).val else late p
  have old (p : ↥P) : combined p.val%p.val=(a p).val := by
    simp [combined,p.property,Nat.mod_eq_of_lt (a p).isLt]
  refine ⟨combined,?_,?_⟩
  · intro n hn
    by_cases yes : ∃ p : ↥P, n%p.val=(a p).val
    · obtain ⟨p,eqn⟩ := yes
      exact ⟨p,p.property |> mem_union_left Q,eqn.trans (old p).symm⟩
    · push_neg at yes
      obtain ⟨q,hq,eqn⟩ := hit n (mem_filter.mpr ⟨hn,yes⟩)
      have out : q∉P := fun h => Finset.disjoint_left.mp dis h hq
      exact ⟨q,mem_union_right _ hq,by simpa [combined,out] using eqn⟩
  · intro p hp d hd
    by_cases h : p∈P
    · rw [old (⟨p,h⟩ : ↥P)]
      exact (mem_filter.mp ((mem_filter.mp ha).2 ⟨p,h⟩)).2 d hd
    · simpa [combined,h] using avoid p ((mem_union.mp hp).resolve_left h) d hd

end TestsProteges687
#print axioms TestsProteges687.count
#print axioms TestsProteges687.cover
