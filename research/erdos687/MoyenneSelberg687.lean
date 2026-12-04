import MomentDistances687
import Mathlib.NumberTheory.PrimeCounting

namespace MoyenneSelberg687
open Finset

def factor (p : ℕ) : ℚ := 1+(2/((p:ℚ)-1))/(p:ℚ)

private theorem lower {p : ℕ} (h : p.Prime) : 1 ≤ factor p := by
  have hp : (1:ℚ) < p := by exact_mod_cast h.one_lt
  unfold factor
  have : 0 ≤ (2/((p:ℚ)-1))/(p:ℚ) := by positivity
  linarith

private theorem envelope (n : ℕ) (hn : 10 ≤ n) :
    (∏ p ∈ n.primesLE, factor p) ≤ 4*((n:ℚ)-1)/((n:ℚ)+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have ps : Nat.primesLE 10 = {2,3,5,7} := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      decide +kernel
    rw [ps]
    norm_num [factor]
  | succ n hn ih =>
    have np : (10:ℚ) ≤ n := by exact_mod_cast hn
    have fp : 0 ≤ factor (n+1) := by
      simp only [factor,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      positivity
    have step : factor (n+1)*(4*((n:ℚ)-1)/((n:ℚ)+1)) ≤ 4*(n:ℚ)/((n:ℚ)+2) := by
      simp only [factor,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have h₀ : (0:ℚ) < n := by linarith
      have h₁ : (0:ℚ) < n+1 := by linarith
      have h₂ : (0:ℚ) < n+2 := by linarith
      field_simp
      nlinarith
    have big : 1 ≤ factor (n+1) := by
      simp only [factor,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have : 0 ≤ (2/(n:ℚ))/((n:ℚ)+1) := by positivity
      linarith
    have cap : 0 ≤ 4*((n:ℚ)-1)/((n:ℚ)+1) := by
      have : 0 ≤ (n:ℚ)-1 := by linarith
      positivity
    rw [Nat.primesLE_succ]
    split_ifs with pr
    · rw [prod_insert (Nat.notMem_primesLE _)]
      convert (mul_le_mul_of_nonneg_left ih fp).trans step using 1 <;> push_cast <;> ring_nf
    · have h := ih.trans ((le_mul_of_one_le_left cap big).trans step)
      convert h using 1 <;> push_cast <;> ring_nf

theorem product (P : Finset ℕ) (R : ℕ) (sub : P ⊆ R.primesLE) :
    (∏ p ∈ P, factor p) ≤ 4 := by
  let n := max R 10
  have inc : P ⊆ n.primesLE := sub.trans (Nat.primesLE_mono (le_max_left R 10))
  have cmp := Finset.prod_le_prod_of_subset_of_one_le₀ inc
    (fun p hp => zero_le_one.trans (lower (Nat.mem_primesLE.mp (inc hp)).2))
    (fun p hp _ => lower (Nat.mem_primesLE.mp hp).2)
  apply (cmp.trans (envelope n (le_max_right R 10))).trans
  apply (div_le_iff₀ (by positivity : 0 < (n:ℚ)+1)).2
  linarith

theorem average (R : ℕ) :
    (∑ j ∈ range R, ∏ p ∈ R.primesLE.filter (fun p => p∣j+1), (1+2/((p:ℚ)-1))) ≤ 4*R := by
  have h := MomentDistances687.majorant R.primesLE R (fun p => 2/((p:ℚ)-1))
    (fun p hp => (Nat.mem_primesLE.mp hp).2) (fun p hp => by
      have : (1:ℚ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      positivity)
  exact h.trans ((mul_le_mul_of_nonneg_left (product _ R Subset.rfl) (Nat.cast_nonneg R)).trans_eq (mul_comm _ _))

end MoyenneSelberg687
#print axioms MoyenneSelberg687.average
