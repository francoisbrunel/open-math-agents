import MargesPaires687

namespace MultipliciteNoyau687
open Finset MargesPaires687

/-- If every batch of a fixed cover removes the prescribed fraction of
one common set, independent deletion of rows bounds its full joint
hit transform, even with a different retention probability at each prime. -/
theorem transform (S P : Finset ℕ) (hits : ℕ → Finset ℕ) (v u : ℕ → ℚ)
    (within : ∀ n ∈ S, hits n ⊆ P)
    (lo : ∀ p ∈ P, 0 ≤ u p) (hi : ∀ p ∈ P, u p ≤ 1)
    (core : ∀ A ⊆ P, (((S.filter fun n => hits n ⊆ A).card) : ℚ)
      ≤ S.card * ∏ p ∈ P \ A, v p) :
    (∑ n ∈ S, ∏ p ∈ hits n, u p) ≤
      S.card * ∏ p ∈ P, (u p + (1-u p)*v p) := by
  classical
  have weight (A : Finset ℕ) (h : A ⊆ P) : 0 ≤ independent P u A :=
    mul_nonneg (prod_nonneg fun p hp => lo p (h hp))
      (prod_nonneg fun p hp => sub_nonneg.mpr (hi p (mem_sdiff.mp hp).1))
  have expand (n : ℕ) (hn : n ∈ S) :
      (∏ p ∈ hits n, u p) =
        ∑ A ∈ P.powerset, if hits n ⊆ A then independent P u A else 0 := by
    rw [← product_moment P (hits n) u (within n hn)]
    simp only [moment,sum_filter]
  rw [sum_congr rfl expand,sum_comm,prod_add,mul_sum]
  apply sum_le_sum
  intro A hA
  have sub := mem_powerset.mp hA
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_mul_distrib]
  have h := mul_le_mul_of_nonneg_right (core A sub) (weight A sub)
  exact h.trans_eq (by unfold independent; ring)

/-- Lower-tail certificate for the actual number of distinct assigned
prime rows hitting a survivor. -/
theorem few (S P : Finset ℕ) (hits : ℕ → Finset ℕ) (v : ℕ → ℚ)
    (within : ∀ n ∈ S, hits n ⊆ P) (t : ℚ) (lo : 0 < t) (hi : t ≤ 1)
    (k : ℕ)
    (core : ∀ A ⊆ P, (((S.filter fun n => hits n ⊆ A).card) : ℚ)
      ≤ S.card * ∏ p ∈ P \ A, v p) :
    (((S.filter fun n => (hits n).card ≤ k).card) : ℚ)*t^k ≤
      S.card * ∏ p ∈ P, (t + (1-t)*v p) := by
  have h := transform S P hits v (fun _ => t) within
    (fun _ _ => lo.le) (fun _ _ => hi) core
  simp only [prod_const] at h
  refine le_trans ?_ h
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  apply sum_le_sum
  intro n hn
  split_ifs with hk
  · exact pow_le_pow_of_le_one lo.le hi hk
  · exact pow_nonneg lo.le _

end MultipliciteNoyau687
#print axioms MultipliciteNoyau687.transform
#print axioms MultipliciteNoyau687.few
