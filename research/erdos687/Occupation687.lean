import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite moment inversion for the frequency of an exact fiber size. -/
namespace Occupation687
open Finset

def trunc (s u m : ℕ) : ℤ :=
  ∑ j ∈ range (m+1), (-1:ℤ)^j * (s.choose (u+j) : ℤ) * ((u+j).choose u : ℤ)

theorem split (s u m : ℕ) : trunc s u m =
    (s.choose u : ℤ) * ∑ j ∈ range (m+1), (-1:ℤ)^j * ((s-u).choose j : ℤ) := by
  unfold trunc
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : s.choose (u+j) * (u+j).choose u = s.choose u * (s-u).choose j := by
    simpa using (Nat.choose_mul (n := s) (k := u+j) (s := u) (by omega))
  have hz : (s.choose (u+j) : ℤ) * ((u+j).choose u : ℤ) =
      (s.choose u : ℤ) * ((s-u).choose j : ℤ) := by exact_mod_cast h
  rw [mul_assoc, hz]
  ring

theorem above (u d m : ℕ) : trunc (u+d+1) u m =
    ((u+d+1).choose u : ℤ) * ((-1:ℤ)^m * (d.choose m : ℤ)) := by
  rw [split, show u+d+1-u = d+1 by omega, Int.alternating_sum_range_choose_eq_choose]

theorem exact_size (u m : ℕ) : trunc u u m=1 := by
  rw [split, Nat.sub_self, Finset.sum_range_succ']
  simp

theorem sandwich (s u m : ℕ) :
    trunc s u (2*m+1) ≤ (if s=u then (1:ℤ) else 0) ∧
    (if s=u then (1:ℤ) else 0) ≤ trunc s u (2*m) := by
  rcases lt_trichotomy s u with h | rfl | h
  · simp [split, Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [exact_size]
  · obtain ⟨d, rfl⟩ : ∃ d, s=u+d+1 := ⟨s-u-1,by omega⟩
    have ne : u+d+1 ≠ u := by omega
    simp only [ne, if_false, above, pow_succ (-1:ℤ) (2*m), pow_mul, neg_one_sq, one_pow]
    constructor <;> first | positivity | simp

end Occupation687
#print axioms Occupation687.sandwich
