import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuatreCouvrants687
open Finset

variable {ι : Type*}

/-- Localize the excess of triples over pairs on distinct sites
with a tagged row and at least two rows in the last band. -/
theorem excess (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (a b : ι → ℕ) :
    (∑ i ∈ S, w i * ((a i : ℝ) * b i - a i)) ≤
      ∑ i ∈ S.filter (fun i => 0 < a i ∧ 2 ≤ b i), w i * ((a i : ℝ) * b i) := by
  rw [sum_filter]
  apply sum_le_sum
  intro i hi
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (hw i hi)
  · by_cases ha : a i = 0
    · simp [ha]
    have hb : b i ≤ 1 := by omega
    have nonpos : (a i : ℝ) * b i - a i ≤ 0 := by
      have upper : (b i : ℝ) ≤ 1 := by exact_mod_cast hb
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (a i)) (sub_nonneg.mpr upper)]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) nonpos

/-- The fourth moment of the lower band and the second moment of
the upper band control concentration of the mixed counting measure. -/
theorem distinct_mass (S : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * a i * b i)^4 ≤
      ((∑ i ∈ S, w i * a i^4) * ∑ i ∈ S, w i) * (∑ i ∈ S, w i * b i^2)^2 := by
  have first := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun i => w i * a i * b i) (f := fun i => w i * a i^2)
    (g := fun i => w i * b i^2) (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by exact le_of_eq (by ring))
  have second := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun i => w i * a i^2) (f := fun i => w i * a i^4) (g := w)
    (fun i hi => mul_nonneg (hw i hi) (by positivity)) hw (fun i _ => by exact le_of_eq (by ring))
  calc
    _ = ((∑ i ∈ S, w i * a i * b i)^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) first 2
    _ = _ := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_right second (sq_nonneg _)

/-- The sign margin for the bands around the square root. After
bounding the logarithm and the integrand, all quantities are rational
polynomials in the exponents and the band width. -/
theorem window {δ u z : ℝ} (hd : 0 < δ) (small : δ ≤ 1/50)
    (hu : 1/2-δ ≤ u) (hz : 1/2-9*δ/10 ≤ z)
    (positive : 0 ≤ 2-3*u-z) :
    (26/25:ℝ)*(2-u-z)*(2-3*u-z) < 4*(11*δ/5)*u := by
  have hb : 2-u-z ≤ 1+19*δ/10 := by linarith
  have he : 2-3*u-z ≤ 39*δ/10 := by linarith
  have cap := mul_le_mul hb he positive (by linarith : 0 ≤ 1+19*δ/10)
  have lows := mul_le_mul_of_nonneg_left hu hd.le
  have rem := mul_nonneg hd.le (sub_nonneg.mpr small)
  nlinarith

end QuatreCouvrants687
#print axioms QuatreCouvrants687.excess
#print axioms QuatreCouvrants687.distinct_mass
#print axioms QuatreCouvrants687.window
