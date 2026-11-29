import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace PicMultiplicite687
open Finset

/-- Partial alternating sum on an aligned site. The cardinality cutoff
is on the actual subsets, rather than an unweighted count of levels. -/
theorem aligned (P : Finset ℕ) (N d : ℕ) (card : P.card=N+1) (hd : d≤P.card) :
    (∑ S ∈ P.powerset.filter (fun S => S.card≤d), (-1:ℤ)^S.card) =
        (-1:ℤ)^d*N.choose d := by
  rw [sum_filter]
  rw [sum_powerset_apply_card (fun s => if s≤d then (-1:ℤ)^s else 0)]
  have sub : range (d+1) ⊆ range (P.card+1) := range_mono (by omega)
  rw [← sum_subset sub (fun j _ hj => by
    have high : ¬j≤d := by simpa using hj
    simp [high])]
  calc
    _ = ∑ j ∈ range (d+1), (-1:ℤ)^j*(N+1).choose j := by
      apply sum_congr rfl
      intro j hj
      simp [Nat.le_of_lt_succ (mem_range.mp hj),card,nsmul_eq_mul,mul_comm]
    _ = _ := Int.alternating_sum_range_choose_eq_choose

/-- A single peak defeats the total test if its charge exceeds the
whole length; all other sites contribute at most one. -/
theorem peak (S : Finset ℕ) (X : ℕ → ℕ) (f : ℕ → ℚ) (n : ℕ)
    (hn : n∈S) (unit : ∀ m ∈ S, X m=0 → f m=1) :
    (∑ m ∈ S, (1-(X m:ℚ))*(f m)^2) ≤ (S.card:ℚ)-(X n-1:ℚ)*(f n)^2 := by
  let w (m : ℕ) := (1-(X m:ℚ))*(f m)^2
  have pt (m : ℕ) (hm : m∈S) : w m ≤ 1 := by
    by_cases h : X m=0
    · simp [w,h,unit m hm h]
    · have one : (1:ℚ) ≤ X m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr one) (sq_nonneg _)).trans zero_le_one
  have bound : (∑ m ∈ S.erase n, w m) ≤ (S.card:ℚ) := by
    calc
      _ ≤ ∑ _m ∈ S.erase n, (1:ℚ) := sum_le_sum fun m hm => pt m (mem_of_mem_erase hm)
      _ ≤ _ := by simpa using (show ((S.erase n).card:ℚ) ≤ S.card by exact_mod_cast card_erase_le)
  change (∑ m ∈ S, w m) ≤ _
  rw [← sum_erase_add _ w hn]
  dsimp only [w]
  dsimp only [w] at bound
  linarith

end PicMultiplicite687
#print axioms PicMultiplicite687.aligned
#print axioms PicMultiplicite687.peak
