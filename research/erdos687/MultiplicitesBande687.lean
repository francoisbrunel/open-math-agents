import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Least-hit factorial moments and quantitative transfer of sieve deficits. -/
namespace MultiplicitesBande687
open Finset

def moment (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ n ∈ S, if 0 < m n then (m n-1).choose j else 0

theorem choose_tail {r d n : ℕ} (rd : r ≤ d) (dn : d ≤ n) :
    n.choose r ≤ n.choose d * d.choose r := by
  rw [Nat.choose_mul rd]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

theorem large_count (S : Finset ℕ) (m : ℕ → ℕ) (d : ℕ) :
    (S.filter (fun n => d < m n)).card ≤ moment S m d := by
  rw [Finset.card_filter, moment]
  apply sum_le_sum
  intro n _
  by_cases h : d < m n
  · simp only [if_pos h, if_pos (by omega : 0 < m n)]
    exact Nat.choose_pos (by omega)
  · simp [h]

theorem truncated_moment (S : Finset ℕ) (m : ℕ → ℕ) {r d : ℕ} (rd : r ≤ d) :
    (∑ n ∈ S, if d < m n then (m n-1).choose r else 0) ≤
      moment S m d * d.choose r := by
  rw [moment, Finset.sum_mul]
  apply sum_le_sum
  intro n _
  by_cases h : d < m n
  · simp only [if_pos h, if_pos (by omega : 0 < m n)]
    exact choose_tail rd (by omega)
  · simp [h]

theorem last_bin (S : Finset ℕ) (m : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    moment S m (d-1) ≤ (S.filter (fun n => m n = d)).card + moment S m d * d := by
  have split : moment S m (d-1) =
      (S.filter (fun n => m n = d)).card +
      ∑ n ∈ S, if d < m n then (m n-1).choose (d-1) else 0 := by
    rw [moment, Finset.card_filter, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rcases lt_trichotomy (m n) d with h | h | h
    · by_cases hz : 0 < m n
      · simp [hz, h.ne, h.not_gt, Nat.choose_eq_zero_of_lt (by omega : m n-1 < d-1)]
      · simp [hz, h.ne, h.not_gt]
    · simp [h, hd]
    · simp [h, h.ne', show 0 < m n by omega]
  rw [split]
  have h := truncated_moment S m (show d-1 ≤ d by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simpa using Nat.add_le_add_left h ((S.filter (fun n => m n = k+1)).card)

theorem children {ι : Type*} (T : Finset ι) (u e : ι → ℝ) {parent base err slack : ℝ}
    (balance : parent = base + ∑ i ∈ T, u i + err) (b : -slack ≤ base)
    (he : ∀ i ∈ T, 0 ≤ e i) (h : ∀ i ∈ T, -e i ≤ u i) :
    ∑ i ∈ T, |u i| ≤ |parent| + slack + |err| + 2*∑ i ∈ T, e i := by
  have mono : (∑ i ∈ T, |u i|) ≤ ∑ i ∈ T, (u i+2*e i) := by
    apply sum_le_sum
    intro i hi
    rw [abs_le]
    constructor <;> linarith [h i hi, he i hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at mono
  linarith [le_abs_self parent, neg_abs_le err]

end MultiplicitesBande687
#print axioms MultiplicitesBande687.last_bin
#print axioms MultiplicitesBande687.children
