import Mathlib.Tactic

namespace TemoinsTriples687
open Finset
open scoped BigOperators

private theorem pointwise (r m : ℕ) :
    (r:ℤ)*(r+1)*(if 0 < m then 1 else 0) + (2*r-1:ℤ)*m*(m-1:ℤ) ≤
      (r:ℤ)*(r+1)*m + (m:ℤ)*(m-1)*(m-2) := by
  by_cases h : 0 < m
  · rw [if_pos h]
    have hm : 0 ≤ (m:ℤ)-1 := by omega
    have quad : 0 ≤ ((m:ℤ)-r)*((m:ℤ)-r-1) := by
      by_cases le : m ≤ r
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [mul_nonneg hm quad]
  · have eq : m=0 := by omega
    simp [eq]

/-- A collection of integer inequalities for the distinct union, using the
ordered pair and triple counts of coincident row hits. -/
theorem union_bound {V : Type*} (S : Finset V) (m : V → ℕ) (r : ℕ) :
    (r:ℤ)*(r+1)*(S.filter fun n => 0 < m n).card +
        (2*r-1:ℤ)*(∑ n ∈ S, (m n:ℤ)*(m n-1:ℤ)) ≤
      (r:ℤ)*(r+1)*(∑ n ∈ S, (m n:ℤ)) +
        ∑ n ∈ S, (m n:ℤ)*(m n-1:ℤ)*(m n-2:ℤ) := by
  classical
  have h := sum_le_sum (fun n (_ : n ∈ S) => pointwise r (m n))
  rw [card_filter]
  push_cast
  simpa only [Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum] using h

theorem obstruction {V : Type*} (S : Finset V) (m : V → ℕ) (r : ℕ)
    (short : (r:ℤ)*(r+1)*(∑ n ∈ S, (m n:ℤ)) +
        (∑ n ∈ S, (m n:ℤ)*(m n-1:ℤ)*(m n-2:ℤ)) <
      (r:ℤ)*(r+1)*S.card + (2*r-1:ℤ)*(∑ n ∈ S, (m n:ℤ)*(m n-1:ℤ))) :
    ∃ n ∈ S, m n=0 := by
  by_contra! h
  have all : S.filter (fun n => 0 < m n) = S := filter_eq_self.mpr (fun n hn => Nat.pos_of_ne_zero (h n hn))
  have b := union_bound S m r
  rw [all] at b
  exact (not_lt_of_ge b) short

end TemoinsTriples687

#print axioms TemoinsTriples687.obstruction
