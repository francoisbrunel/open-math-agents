import Mathlib.Tactic

namespace TransfertCarre687
open Finset

/-- A negative model mean forces a weighted sum of discrepancies in
every actually covered interval. Each column will be one CRT pattern. -/
theorem discrepancy {α ι : Type*} (S : Finset α) (J : Finset ι)
    (z q : α → ℚ) (c density : ι → ℚ) (hit : ι → α → ℚ)
    (cover : ∀ n ∈ S, 1 ≤ z n)
    (expand : ∀ n ∈ S, (z n - 1) * q n ^ 2 = ∑ j ∈ J, c j * hit j n) :
    -(S.card : ℚ) * (∑ j ∈ J, c j * density j) ≤
      ∑ j ∈ J, c j * ((∑ n ∈ S, hit j n) - S.card * density j) := by
  have good : 0 ≤ ∑ n ∈ S, (z n - 1) * q n ^ 2 :=
    sum_nonneg fun n hn => mul_nonneg (sub_nonneg.mpr (cover n hn)) (sq_nonneg _)
  have total : 0 ≤ ∑ j ∈ J, c j * ∑ n ∈ S, hit j n := by
    simpa only [sum_comm (s := S) (t := J), ← mul_sum] using
      (good.trans_eq (sum_congr rfl expand))
  simp only [mul_sub, sum_sub_distrib]
  rw [show (∑ j ∈ J, c j * (S.card * density j)) =
     S.card * ∑ j ∈ J, c j * density j by
      rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)]
  linarith

/-- All Bernoulli factors equal minus one at a common anchor. -/
theorem alternating_peak (k d : ℕ) :
    (∑ j ∈ range (d+1), ((-1)^j * (k+1).choose j : ℤ))^2 = (k.choose d : ℤ)^2 := by
  rw [Int.alternating_sum_range_choose_eq_choose, mul_pow, ← pow_mul, Nat.mul_comm d 2, pow_mul]
  norm_num

/-- A single common anchor can dominate the interval even when many
other positions are missed. This obstructs a uniform negative-mean test. -/
theorem peak {α : Type*} [DecidableEq α] (S : Finset α) (a : α) (ha : a ∈ S)
    (z : α → ℕ) (q : α → ℚ) (D : ℚ) (zero : ∀ n ∈ S, z n = 0 → q n = D) :
    ((z a : ℚ)-1)*q a^2 - ((S.erase a).card : ℚ)*D^2 ≤
      ∑ n ∈ S, ((z n : ℚ)-1)*q n^2 := by
  have low (n) (hn : n ∈ S.erase a) : -(D^2) ≤ ((z n : ℚ)-1)*q n^2 := by
    by_cases h : z n = 0
    · rw [zero n (mem_of_mem_erase hn) h, h]
      norm_num
    · have one : (1 : ℚ) ≤ z n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith [sq_nonneg D, mul_nonneg (sub_nonneg.mpr one) (sq_nonneg (q n))]
  have hsum := sum_le_sum low
  rw [← sum_erase_add _ _ ha]
  simp only [sum_const, nsmul_eq_mul, mul_neg] at hsum
  linarith

end TransfertCarre687
#print axioms TransfertCarre687.discrepancy
#print axioms TransfertCarre687.alternating_peak
#print axioms TransfertCarre687.peak
