import Mathlib

namespace QuotientsExterieurs687
open Finset

/-- A bound for the number of denominators whose short quotient windows
contain at least m exceptional integer starting points. -/
theorem sample_budget (B E : Finset ℕ) {T D L m : ℕ} (hL : 0 < L)
    (starts : ∀ s ∈ E, L ≤ s)
    (windows : ∀ p ∈ B, m ≤ (E.filter fun s => T ≤ p*s ∧ p*s ≤ T+D).card) :
    B.card*m ≤ E.card*(D/L+2) := by
  classical
  let hit (p s : ℕ) := T ≤ p*s ∧ p*s ≤ T+D
  have row (s : ℕ) (hs : s ∈ E) : (B.filter fun p => hit p s).card ≤ D/L+2 := by
    have sl := starts s hs
    have sp : 0 < s := by omega
    have inc : B.filter (fun p => hit p s) ⊆ Icc (T/s) (T/s+D/s+1) := by
      intro p hp
      obtain ⟨lo,hi⟩ := (mem_filter.mp hp).2
      apply mem_Icc.mpr
      exact ⟨(Nat.div_le_div_right lo).trans (by rw [Nat.mul_div_cancel _ sp]),
        ((Nat.le_div_iff_mul_le sp).mpr hi).trans (Nat.add_div_le_div_add_div_add_one T D s)⟩
    have size := card_le_card inc
    rw [Nat.card_Icc] at size
    have anti : D/s ≤ D/L := (Nat.le_div_iff_mul_le hL).mpr
      ((Nat.mul_le_mul_left (D/s) sl).trans (Nat.div_mul_le_self _ _))
    exact size.trans (le_trans (by
      rw [show T/s+D/s+1+1 = T/s+(D/s+2) by omega, Nat.add_sub_cancel_left]) (Nat.add_le_add_right anti 2))
  calc
    _ = ∑ _p ∈ B, m := by simp
    _ ≤ ∑ p ∈ B, (E.filter fun s => hit p s).card := sum_le_sum windows
    _ = ∑ s ∈ E, (B.filter fun p => hit p s).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _s ∈ E, (D/L+2) := sum_le_sum row
    _ = _ := by simp

theorem final_margin : 2*Real.log (3/2) + 1/50 < (3/5)*(1+Real.log (3/2)) := by
  have expBound := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 51/125) 4
  have h : Real.log (3/2) < 51/125 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ expBound
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

theorem semiprime_slack {v t : ℝ} (hv : v ≤ 9/5) (ht : t ≤ 13/15) :
    (2/15)*(v-t) + 2/225 ≤ 1-t := by linarith

theorem semiprime_margin :
    2*Real.log (100/97) + 1/50 < (4/(9/5)^2)*(13/15-4/5) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100/97)
  linarith

end QuotientsExterieurs687
#print axioms QuotientsExterieurs687.sample_budget
#print axioms QuotientsExterieurs687.final_margin
#print axioms QuotientsExterieurs687.semiprime_slack
#print axioms QuotientsExterieurs687.semiprime_margin
