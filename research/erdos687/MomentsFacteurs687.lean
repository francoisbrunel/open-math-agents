import Multiplicateurs687
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators

namespace MomentsFacteurs687

/-- A Rankin bound on a finite family of exponent vectors. Each coordinate
can use any finite set of nonnegative integer exponents. -/
theorem vector_bound {ι : Type*} [Fintype ι] (rows : Finset (ι → ℕ))
    (a : ι → ℝ) {t level : ℝ} (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t)
    (small : ∀ i, t*a i < 1) (threshold : ∀ e ∈ rows, level ≤ t^(∑ i, e i)) :
    level * (∑ e ∈ rows, ∏ i, (a i)^(e i)) ≤ ∏ i, (1-t*a i)⁻¹ := by
  classical
  let exps := fun i : ι => rows.image (fun e => e i)
  have sub : rows ⊆ Fintype.piFinset exps := by
    intro e he
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ he)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ rows, ∏ i, (t*a i)^(e i) := by
      apply Finset.sum_le_sum
      intro e he
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_right (threshold e he)
        (Finset.prod_nonneg fun i _ => pow_nonneg (ha i) _)
    _ ≤ ∑ e ∈ Fintype.piFinset exps, ∏ i, (t*a i)^(e i) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun e _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (mul_nonneg ht (ha i)) _)
    _ = ∏ i, ∑ j ∈ exps i, (t*a i)^j :=
      (Finset.prod_univ_sum exps (fun i j => (t*a i)^j)).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg (mul_nonneg ht (ha i)) _
      · intro i _
        exact sum_le_hasSum (exps i) (fun j _ => pow_nonneg (mul_nonneg ht (ha i)) j)
          (hasSum_geometric_of_lt_one (mul_nonneg ht (ha i)) (small i))

theorem integer_bound (nums primes : Finset ℕ) {t level : ℝ} (ht : 0 ≤ t)
    (nz : ∀ n ∈ nums, n ≠ 0) (support : ∀ n ∈ nums, n.primeFactors ⊆ primes)
    (small : ∀ p ∈ primes, t < p)
    (threshold : ∀ n ∈ nums, level ≤ t^(∑ p ∈ primes, n.factorization p)) :
    level * (∑ n ∈ nums, (n:ℝ)⁻¹) ≤ ∏ p ∈ primes, (1-t/(p:ℝ))⁻¹ := by
  classical
  let idx := fun (n : ℕ) (p : primes) => n.factorization p
  have recover (n : ℕ) (hn : n ∈ nums) : (∏ p : primes, (p:ℕ)^idx n p) = n := by
    change (∏ p : primes, (p:ℕ)^n.factorization p) = n
    rw [Finset.prod_coe_sort primes (fun p : ℕ => p^n.factorization p)]
    calc
      _ = ∏ p ∈ n.primeFactors, p^n.factorization p := by
        apply (Finset.prod_subset (support n hn) _).symm
        intro p hp outside
        have z : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using outside)
        simp [z]
      _ = n := (Nat.prod_primeFactors_pow_factorization (nz n hn)).symm
  have inject : Set.InjOn idx nums := by
    intro n hn m hm eq
    rw [← recover n hn, ← recover m hm, eq]
  have bound := vector_bound (nums.image idx) (fun p : primes => ((p:ℕ):ℝ)⁻¹)
    (t := t) (level := level) (fun _ => by positivity) ht
    (fun p => by
      have hp := small p p.property
      rw [← div_eq_mul_inv]
      exact (div_lt_one (ht.trans_lt hp)).mpr hp)
    (by
      intro e he
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp he
      change level ≤ t^(∑ p : primes, n.factorization p)
      rw [Finset.sum_coe_sort primes (fun p : ℕ => n.factorization p)]
      exact threshold n hn)
  rw [Finset.sum_image inject] at bound
  have term (n : ℕ) (hn : n ∈ nums) :
      (∏ p : primes, (((p:ℕ):ℝ)⁻¹)^(idx n p)) = (n:ℝ)⁻¹ := by
    simp_rw [inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast recover n hn
  rw [Finset.sum_congr rfl term] at bound
  rw [← Finset.prod_coe_sort primes (fun p : ℕ => (1-t/(p:ℝ))⁻¹)]
  simpa only [div_eq_mul_inv] using bound

end MomentsFacteurs687

#print axioms MomentsFacteurs687.integer_bound
