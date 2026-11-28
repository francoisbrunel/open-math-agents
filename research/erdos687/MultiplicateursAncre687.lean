import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace MultiplicateursAncre687
noncomputable section
open Finset

/-- Exponent law for a prime whose chosen residue differs from the
anchor. For p=2 it enforces an even multiplier. -/
def mass (p : ℝ) (j : ℕ) : ℝ :=
  if j=0 then (p-2)/(p-1) else p⁻¹^j

theorem distribution (p : ℝ) (hp : 2 ≤ p) : HasSum (mass p) 1 := by
  have pos : 0 < p := by linarith
  have lt : p⁻¹ < 1 := (inv_lt_one₀ pos).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr pos.le) lt).mul_right p⁻¹
  have tail : HasSum (fun j : ℕ => mass p (j+1)) ((1-p⁻¹)⁻¹*p⁻¹) := by
    simpa [mass,pow_succ] using h
  apply (hasSum_nat_add_iff' 1).mp
  convert tail using 1
  simp [mass]
  field_simp [show p-1 ≠ 0 by linarith]
  ring

theorem mean_exponent (p : ℝ) (hp : 2 ≤ p) :
    HasSum (fun j : ℕ => (j:ℝ)*mass p j) (p/(p-1)^2) := by
  have pos : 0 < p := by linarith
  have lt : ‖p⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le)]
    exact (inv_lt_one₀ pos).mpr (by linarith)
  have h := hasSum_coe_mul_geometric_of_norm_lt_one lt
  have eq (j : ℕ) : (j:ℝ)*mass p j = j*p⁻¹^j := by
    by_cases z : j=0 <;> simp [mass,z]
  simp_rw [eq]
  convert h using 1
  field_simp [show p-1 ≠ 0 by linarith]

/-- Finite removal of a tail of high log-cost. Applied to exponent
boxes and then passed to their increasing union. -/
theorem truncate {ι : Type*} (S : Finset ι) (w cost : ι → ℝ) {L : ℝ}
    (pos : ∀ i ∈ S, 0 ≤ w i) (nonneg : ∀ i ∈ S, 0 ≤ cost i) :
    L*((∑ i ∈ S, w i) - ∑ i ∈ S with cost i ≤ L, w i) ≤ ∑ i ∈ S, w i*cost i := by
  classical
  rw [sum_filter, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h : cost i ≤ L
  · simp [h,mul_nonneg (pos i hi) (nonneg i hi)]
  · simp [h,mul_comm L]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (pos i hi)

/-- Local convolution gains for an extra excluded class in the
large-sieve denominator. Their normalized selection probability is
1/(p-1), the source of the logarithmic loss in the denominator. -/
theorem sieve_gain (p : ℝ) (hp : 2 < p) :
    (2/(p-2)-1/(p-1))*((p-1)/p) = 1/(p-2) ∧
    (1+1/(p-2))*(1-1/(p-1))=1 ∧
    (1/(p-2))/(1+1/(p-2))=1/(p-1) := by
  have a : p-1 ≠ 0 := by linarith
  have b : p-2 ≠ 0 := by linarith
  have c : p ≠ 0 := by linarith
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · have id : 1+1/(p-2) = (p-1)/(p-2) := by field_simp; ring
    rw [id, div_div_eq_mul_div]
    field_simp

end
end MultiplicateursAncre687
#print axioms MultiplicateursAncre687.distribution
#print axioms MultiplicateursAncre687.mean_exponent
#print axioms MultiplicateursAncre687.truncate
#print axioms MultiplicateursAncre687.sieve_gain
