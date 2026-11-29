import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace QueuePremiers687
open Finset

private theorem band (P : Finset ℕ) {z : ℕ} (hz : 2 ≤ z)
    (inside : ∀ p ∈ P, z < p ∧ p ≤ 2*z ∧ p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 16/((z:ℝ)*Real.log z) := by
  have zp : (0:ℝ)<z := by exact_mod_cast (show 0 < z by omega)
  have lp : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have sub : P ⊆ (2*z).primesLE := fun p hp => Nat.mem_primesLE.mpr (inside p hp).2
  have size : (P.card:ℝ)*Real.log z ≤ Chebyshev.theta ((2*z:ℕ):ℝ) := calc
    _ = ∑ _p ∈ P, Real.log (z:ℝ) := by simp
    _ ≤ ∑ p ∈ P, Real.log (p:ℝ) := sum_le_sum fun p hp =>
      Real.log_le_log zp (by exact_mod_cast (inside p hp).1.le)
    _ ≤ _ := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      exact (Nat.mem_primesLE.mp hp).2.log_pos.le
  have bound : (P.card:ℝ) ≤ 8*(2*z)/Real.log z := by
    apply (le_div_iff₀ lp).mpr
    have cheb := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (2*z))
    have total := size.trans cheb
    push_cast at total
    have four := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    nlinarith [mul_le_mul_of_nonneg_right four zp.le]
  calc
    _ ≤ ∑ _p ∈ P, 1/(z:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have le : (z:ℝ) ≤ p := by exact_mod_cast (inside p hp).1.le
      gcongr
    _ = P.card * (1/(z:ℝ)^2) := by simp
    _ ≤ (8*(2*z)/Real.log z)*(1/(z:ℝ)^2) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by field_simp; ring

private theorem dyadic (k : ℕ) (P : Finset ℕ) {z : ℕ} (hz : 2 ≤ z)
    (inside : ∀ p ∈ P, z < p ∧ p ≤ 2^k*z ∧ p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 32/((z:ℝ)*Real.log z) := by
  induction k generalizing P z with
  | zero =>
    have empty : P=∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have h := inside p hp
      simp only [pow_zero,one_mul] at h
      omega
    rw [empty,sum_empty]
    have lp := Real.log_pos (show (1:ℝ)<z by exact_mod_cast (show 1 < z by omega))
    positivity
  | succ k ih =>
    let A := P.filter fun p => p ≤ 2*z
    have small := band A hz (by
      intro p hp
      obtain ⟨hP,cap⟩ := mem_filter.mp hp
      exact ⟨(inside p hP).1,cap,(inside p hP).2.2⟩)
    have large := ih (P\A) (z := 2*z) (by omega) (by
      intro p hp
      obtain ⟨hP,out⟩ := mem_sdiff.mp hp
      have lower : ¬p ≤ 2*z := fun le => out (mem_filter.mpr ⟨hP,le⟩)
      have up := (inside p hP).2.1
      rw [pow_succ, mul_assoc] at up
      exact ⟨by omega,up,(inside p hP).2.2⟩)
    have zp : (0:ℝ)<z := by exact_mod_cast (show 0 < z by omega)
    have lp := Real.log_pos (show (1:ℝ)<z by exact_mod_cast (show 1 < z by omega))
    have logle := Real.log_le_log zp (show (z:ℝ) ≤ 2*(z:ℝ) by linarith)
    push_cast at large
    have replace : 32/(2*(z:ℝ)*Real.log (2*(z:ℝ))) ≤ 32/(2*z*Real.log z) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    have eqn := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)^2) (show A ⊆ P from filter_subset _ _)
    rw [← eqn]
    exact (add_le_add (large.trans replace) small).trans_eq (by field_simp; ring)

theorem reciprocal_squares (P : Finset ℕ) {z : ℕ} (hz : 2 ≤ z)
    (prime : ∀ p ∈ P, z < p ∧ p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 32/((z:ℝ)*Real.log z) := by
  apply dyadic (P.sup id) P hz
  intro p hp
  have le : p ≤ P.sup id := le_sup (f := id) hp
  have pow := Nat.lt_two_pow_self (n := P.sup id)
  exact ⟨(prime p hp).1,le.trans ((Nat.le_of_lt pow).trans (Nat.le_mul_of_pos_right _ (by omega))),(prime p hp).2⟩

end QueuePremiers687
#print axioms QueuePremiers687.reciprocal_squares
