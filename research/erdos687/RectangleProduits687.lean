import SondesSousSeuil687
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangleProduits687
open Finset

theorem inside {P p q C : ℝ} (pos : 0 < P) (pl : P/3 ≤ p) (pu : p ≤ P/2)
    (ql : P ≤ q) (qu : q ≤ 5*P/4) (cl : -(P^2)/10 ≤ C) (cu : C ≤ P^2/10) :
    0 < p*q-C ∧ p*q-C ≤ P^2 := by
  have lo := mul_le_mul pl ql (by linarith : 0 ≤ P) (by linarith : 0 ≤ p)
  have hi := mul_le_mul pu qu (by linarith : 0 ≤ q) (by linarith : 0 ≤ P/2)
  constructor <;> nlinarith [sq_pos_of_pos pos]

theorem distinct {p q r s : ℕ} (a : p.Prime) (b : q.Prime)
    (c : r.Prime) (d : s.Prime) (ordered : p<q) (ordered' : r<s)
    (same : p*q=r*s) : p=r ∧ q=s := by
  have dp : p ∣ r*s := same ▸ dvd_mul_right p q
  have dr : r ∣ p*q := same.symm ▸ dvd_mul_right r s
  rcases (DoublesSemipremiers687.owners c d a).mp dp with h|h
  · subst r
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left a.pos same⟩
  · rcases (DoublesSemipremiers687.owners a b c).mp dr with e|e <;> omega

/-- Dyadic passage from the two weighted large-sieve bounds to the bilinear error. -/
theorem block {ι : Type*} (T : Finset ι) (w u v : ι → ℝ) (hw : ∀ i∈T, 0 ≤ w i)
    (hu : ∀ i∈T, 0 ≤ u i) (hv : ∀ i∈T, 0 ≤ v i)
    (Q U V : ℝ) (den : ι → ℝ) (cost : ∀ i∈T, Q*den i ≤ w i)
    (pos : 0 ≤ Q*(∑ i ∈ T, den i*(u i*v i)))
    (one : (∑ i ∈ T, w i*(u i)^2) ≤ U) (two : (∑ i ∈ T, w i*(v i)^2) ≤ V) :
    (Q*(∑ i ∈ T, den i*(u i*v i)))^2 ≤ U*V := by
  have scale : Q*(∑ i ∈ T, den i*(u i*v i)) ≤ ∑ i ∈ T, w i*(u i*v i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (cost i hi) (mul_nonneg (hu i hi) (hv i hi)))
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (f:=fun i => w i*(u i)^2) (g:=fun i => w i*(v i)^2)
    (r:=fun i => w i*(u i*v i))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by exact le_of_eq (by ring))
  have zero : 0 ≤ ∑ i ∈ T, w i*(v i)^2 := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have up : 0 ≤ U := (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg (u i)))).trans one
  exact (by nlinarith [mul_nonneg (sub_nonneg.mpr scale) (add_nonneg (pos.trans scale) pos)] :
      (Q*(∑ i ∈ T, den i*(u i*v i)))^2 ≤ (∑ i ∈ T, w i*(u i*v i))^2).trans
    (cs.trans (mul_le_mul one two zero up))

end RectangleProduits687
#print axioms RectangleProduits687.inside
#print axioms RectangleProduits687.distinct
#print axioms RectangleProduits687.block
