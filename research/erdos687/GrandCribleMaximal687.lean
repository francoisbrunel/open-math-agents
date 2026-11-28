import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The maximal large-sieve estimate for nested stocks reduces to
an ordinary large sieve on the blocks of a single dyadic decomposition. -/
namespace GrandCribleMaximal687
open Finset
open scoped BigOperators

theorem energy {F B : Type*} [DecidableEq B] (freq : Finset F) (blocks : Finset B)
    (selected : F → Finset B) (amplitude : F → ℝ) (blockNorm : B → F → ℝ)
    (mass : B → ℝ) {L K M : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (inside : ∀ t ∈ freq, selected t ⊆ blocks)
    (length : ∀ t ∈ freq, ((selected t).card : ℝ) ≤ L)
    (spectrum : ∀ t ∈ freq, |amplitude t| ≤ ∑ b ∈ selected t, blockNorm b t)
    (sieve : ∀ b ∈ blocks, ∑ t ∈ freq, blockNorm b t ^ 2 ≤ K * mass b)
    (levels : ∑ b ∈ blocks, mass b ≤ L * M) :
    ∑ t ∈ freq, amplitude t ^ 2 ≤ L^2 * K * M := by
  have each (t : F) (ht : t ∈ freq) :
      amplitude t ^ 2 ≤ L * ∑ b ∈ blocks, blockNorm b t ^ 2 := by
    have cs : (∑ b ∈ selected t, blockNorm b t)^2 ≤
        ((selected t).card:ℝ) * ∑ b ∈ selected t, blockNorm b t ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have subset := sum_le_sum_of_subset_of_nonneg (inside t ht)
      (fun b _ _ => sq_nonneg (blockNorm b t))
    have first := pow_le_pow_left₀ (abs_nonneg (amplitude t)) (spectrum t ht) 2
    rw [sq_abs] at first
    exact (first.trans cs).trans (mul_le_mul (length t ht) subset
      (sum_nonneg fun _ _ => sq_nonneg _) hL)
  calc
    _ ≤ ∑ t ∈ freq, L * ∑ b ∈ blocks, blockNorm b t ^ 2 := sum_le_sum each
    _ = L * ∑ b ∈ blocks, ∑ t ∈ freq, blockNorm b t ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ L * ∑ b ∈ blocks, K * mass b :=
      mul_le_mul_of_nonneg_left (sum_le_sum sieve) hL
    _ = L * (K * ∑ b ∈ blocks, mass b) := by rw [← mul_sum]
    _ ≤ L * (K * (L * M)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left levels hK) hL
    _ = _ := by ring

theorem rank_excess {T : Type*} (choices : Finset T) (load : T → ℝ)
    (mean : ℝ) (a : T) :
    let R := choices.filter fun r => load a ≤ load r
    (R.card : ℝ) * (max (load a - mean) 0)^2 ≤
      ∑ r ∈ choices, (load r - mean)^2 := by
  classical
  intro R
  by_cases pos : mean ≤ load a
  · rw [max_eq_left (sub_nonneg.mpr pos)]
    calc
      _ = ∑ _r ∈ R, (load a - mean)^2 := by simp
      _ ≤ ∑ r ∈ R, (load r - mean)^2 := by
        apply sum_le_sum
        intro r hr
        exact pow_le_pow_left₀ (sub_nonneg.mpr pos)
          (sub_le_sub_right (mem_filter.mp hr).2 mean) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => sq_nonneg _)
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge pos))]
    simpa using (sum_nonneg (fun r (_ : r ∈ choices) => sq_nonneg (load r-mean)))

theorem band_excess {P : Type*} (ps : Finset P) (excess rank count variance : P → ℝ)
    (positive : ∀ p ∈ ps, 0 < rank p) (num : ∀ p ∈ ps, 0 ≤ count p)
    (var : ∀ p ∈ ps, 0 ≤ variance p)
    (bound : ∀ p ∈ ps, rank p * excess p ^ 2 ≤ count p * variance p) :
    (∑ p ∈ ps, excess p)^2 ≤
      (∑ p ∈ ps, count p/rank p) * ∑ p ∈ ps, variance p := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul ps
    (fun p hp => div_nonneg (num p hp) (positive p hp).le) var
  intro p hp
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (positive p hp)).mpr
  simpa only [mul_comm (excess p^2) (rank p)] using bound p hp

end GrandCribleMaximal687
#print axioms GrandCribleMaximal687.energy
#print axioms GrandCribleMaximal687.rank_excess
#print axioms GrandCribleMaximal687.band_excess
