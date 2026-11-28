import MomentsFacteurs687
import Mathlib.Algebra.Order.Field.Basic

namespace VoisinagesFacteurs687
open scoped BigOperators

/-- A uniform bound on the union of all translated exceptional sets.
The shifts can have either sign and every integer in the union is
counted only once. -/
theorem count (nums primes : Finset ℕ) (shifts : Finset ℤ) (B : ℕ)
    {t level : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ level)
    (bounds : ∀ n ∈ nums, 0 < n ∧ n ≤ B)
    (support : ∀ n ∈ nums, n.primeFactors ⊆ primes)
    (small : ∀ p ∈ primes, t < p)
    (threshold : ∀ n ∈ nums, level ≤ t^(∑ p ∈ primes, n.factorization p)) :
    level*((shifts.biUnion fun j => nums.image fun n : ℕ => (n:ℤ)+j).card:ℝ)
      ≤ (shifts.card:ℝ)*B*∏ p ∈ primes, (1-t/(p:ℝ))⁻¹ := by
  classical
  have weighted := MomentsFacteurs687.integer_bound nums primes ht
    (fun n hn => (bounds n hn).1.ne') support small threshold
  have mass : (nums.card:ℝ) ≤ (B:ℝ)*(∑ n ∈ nums, (n:ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _n ∈ nums, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨pos,le⟩ := bounds n hn
        rw [← div_eq_mul_inv]
        exact (one_le_div (by exact_mod_cast pos)).mpr (by exact_mod_cast le)
  have sizes : (shifts.biUnion fun j => nums.image fun n : ℕ => (n:ℤ)+j).card
      ≤ shifts.card*nums.card := calc
    _ ≤ ∑ j ∈ shifts, (nums.image fun n : ℕ => (n:ℤ)+j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ shifts, nums.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp
  have underlying : level*(nums.card:ℝ) ≤ B*∏ p ∈ primes, (1-t/(p:ℝ))⁻¹ := calc
    _ ≤ level*((B:ℝ)*(∑ n ∈ nums, (n:ℝ)⁻¹)) := mul_le_mul_of_nonneg_left mass hl
    _ = (B:ℝ)*(level*(∑ n ∈ nums, (n:ℝ)⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left weighted (Nat.cast_nonneg _)
  calc
    _ ≤ level*((shifts.card:ℝ)*nums.card) := mul_le_mul_of_nonneg_left (by exact_mod_cast sizes) hl
    _ = shifts.card*(level*(nums.card:ℝ)) := by ring
    _ ≤ shifts.card*((B:ℝ)*∏ p ∈ primes, (1-t/(p:ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left underlying (Nat.cast_nonneg _)
    _ = _ := by ring

end VoisinagesFacteurs687

#print axioms VoisinagesFacteurs687.count
