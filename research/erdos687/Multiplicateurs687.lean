import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The multiplier distribution for targets m*q with q prime above
the cutoff. A nonzero forbidden row moves mass to positive exponents. -/
namespace Multiplicateurs687

noncomputable def mass (p : ℝ) (j : ℕ) : ℝ :=
  p⁻¹^j - (if j=0 then (p-1)⁻¹ else 0)

theorem unit_weight {p : ℝ} (hp : 2 ≤ p) : mass p 0=(p-2)/(p-1) := by
  simp only [mass, pow_zero, ite_true]
  field_simp [show p-1 ≠ 0 by linarith]
  <;> ring

theorem divisible_weight (p : ℝ) (j : ℕ) : mass p (j+1)=p⁻¹^(j+1) := by
  simp [mass]

theorem mass_nonneg {p : ℝ} (hp : 2 ≤ p) (j : ℕ) : 0 ≤ mass p j := by
  cases j with
  | zero => rw [unit_weight hp]; exact div_nonneg (by linarith) (by linarith)
  | succ j => rw [divisible_weight]; exact pow_nonneg (inv_nonneg.mpr (by linarith)) _

theorem conservation {p : ℝ} (hp : 2 ≤ p) : HasSum (mass p) 1 := by
  have pos : 0 < p := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr pos.le)
    ((inv_lt_one₀ pos).mpr (by linarith))).sub (hasSum_ite_eq (0:ℕ) (p-1)⁻¹)
  have eq : (1-p⁻¹)⁻¹-(p-1)⁻¹=1 := by
    rw [show 1-p⁻¹=(p-1)/p by field_simp [pos.ne'], inv_div]
    field_simp [pos.ne',show p-1 ≠ 0 by linarith]
    <;> ring
  change HasSum (fun j : ℕ => p⁻¹^j - if j=0 then (p-1)⁻¹ else 0) 1
  simpa only [Pi.sub_apply,eq] using! h

/-- On a common sample of exponents, replacing any set of nonzero
rows by zero rows decreases the multiplier. -/
theorem mask_product (primes active : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ primes, 1 ≤ p) :
    ∏ p ∈ primes, p^(if p ∈ active then e p else 0) ≤ ∏ p ∈ primes, p^(e p) := by
  apply Finset.prod_le_prod
  intro p mem
  by_cases ha : p ∈ active
  · simp [ha]
  · simpa [ha] using (one_le_pow₀ (n := e p) (hp p mem))

theorem cdf_min {Ω : Type*} (samples : Finset Ω) (weight : Ω → ℝ)
    (hw : ∀ ω ∈ samples, 0 ≤ weight ω) (powers : Ω → ℕ → ℕ)
    (primes active : Finset ℕ) (hp : ∀ p ∈ primes, 1 ≤ p) (bound : ℕ) :
    (∑ ω ∈ samples, if (∏ p ∈ primes, p^(powers ω p)) ≤ bound then weight ω else 0)
      ≤ ∑ ω ∈ samples, if (∏ p ∈ primes, p^(if p ∈ active then powers ω p else 0)) ≤ bound
          then weight ω else 0 := by
  apply Finset.sum_le_sum
  intro ω hω
  have sub := mask_product primes active (powers ω) hp
  by_cases full : (∏ p ∈ primes, p^(powers ω p)) ≤ bound
  · rw [if_pos full, if_pos (sub.trans full)]
  · simp only [full,ite_false]
    split <;> first | exact hw ω hω | exact le_rfl

theorem product_mass (primes active : Finset ℕ) (hp : ∀ p ∈ primes, 2 ≤ p) :
    (∏ p ∈ primes, ∑' j : ℕ, if p ∈ active then mass p j else if j=0 then (1:ℝ) else 0)=1 := by
  apply Finset.prod_eq_one
  intro p mem
  by_cases ha : p ∈ active
  · simpa only [ha,ite_true] using (conservation (p := (p:ℝ)) (by exact_mod_cast hp p mem)).tsum_eq
  · simp only [ha,ite_false]
    exact (hasSum_ite_eq (0:ℕ) (1:ℝ)).tsum_eq

theorem local_cancellation {p : ℝ} (hp : 2 < p) :
    ((p-2)/(p-1))*(1+1/(p-2))=1 := by
  field_simp [show p-1 ≠ 0 by linarith,show p-2 ≠ 0 by linarith]
  <;> ring

end Multiplicateurs687
#print axioms Multiplicateurs687.conservation
#print axioms Multiplicateurs687.mask_product
#print axioms Multiplicateurs687.cdf_min
#print axioms Multiplicateurs687.product_mass
#print axioms Multiplicateurs687.local_cancellation
