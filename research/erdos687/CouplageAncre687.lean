import MultiplicateursAncre687

namespace CouplageAncre687
open MultiplicateursAncre687
noncomputable section

def geometric (p : ℝ) (j : ℕ) := (1-p⁻¹)*p⁻¹^j
def correction (p : ℝ) := 1/(p-1)^2

/-- The exceptional exponent is the ordinary prime geometric exponent
plus an independent Bernoulli correction of mean 1/(p-1)^2. -/
theorem exact_coupling (p : ℝ) (hp : 2 ≤ p) (j : ℕ) :
    mass p j = (1-correction p)*geometric p j +
      (match j with | 0 => 0 | k+1 => correction p*geometric p k) := by
  have h₁ : p-1 ≠ 0 := by linarith
  have h₀ : p ≠ 0 := by linarith
  cases j with
  | zero =>
    simp [mass,geometric,correction]
    field_simp
    ring
  | succ j =>
    simp [mass,geometric,correction,pow_succ]
    field_simp
    ring

/-- An additional independent exceptional exponent can only decrease
the expected value of a decreasing test of the multiplier. -/
theorem additional_prime {ι : Type*} (S : Finset ι) (prob : ι → ℝ)
    (mult : ι → ℕ) (m : ℕ) (f : ℕ → ℝ) (dec : Antitone f)
    (pos : ∀ j ∈ S, 0 ≤ prob j) (norm : ∑ j ∈ S, prob j = 1)
    (one : ∀ j ∈ S, 1 ≤ mult j) :
    ∑ j ∈ S, prob j*f (m*mult j) ≤ f m := by
  calc
    _ ≤ ∑ j ∈ S, prob j*f m := by
      apply Finset.sum_le_sum
      intro j hj
      have hm := Nat.mul_le_mul_left m (one j hj)
      exact mul_le_mul_of_nonneg_left (dec (by simpa using hm)) (pos j hj)
    _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

end
end CouplageAncre687
#print axioms CouplageAncre687.exact_coupling
#print axioms CouplageAncre687.additional_prime
