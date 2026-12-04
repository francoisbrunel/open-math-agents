import CentresRationnels687

namespace PhasePrimorielle687
open Finset

/-- Every divisor of the middle product sees the same offset after
the rational approximation is written as an integer identity. -/
theorem aligned {M p D k t b : ℤ} (factor : p ∣ M) (center : b = k*M-D*t) :
    p ∣ D*(-t)-b := by
  have h : p ∣ -(k*M) := dvd_neg.mpr (dvd_mul_of_dvd_right factor k)
  convert h using 1
  rw [center]
  ring

/-- Ordinary zero classes on the translated interval cannot hit a
protected displacement in any modulus dividing the middle product.
The offset and numerator may be negative. -/
theorem escape {M D k t b n p : ℤ} (factor : p ∣ M) (center : b = k*M-D*t)
    (protectedSite : ¬ p ∣ D*n-b) : ¬ p ∣ t+n := by
  intro hit
  have h := dvd_add (dvd_mul_of_dvd_right hit D) (aligned factor center)
  apply protectedSite
  convert h using 1
  ring

/-- If the early and terminal primes also spare this position,
it is a hole for the whole primorial interval. -/
theorem hole (P E : Finset ℕ) {M D k t b n : ℤ} (center : b=k*M-D*t)
    (outside : ∀ p∈E, ¬(p:ℤ) ∣ t+n)
    (middle : ∀ p∈P, p∉E → (p:ℤ) ∣ M ∧ ¬(p:ℤ) ∣ D*n-b) :
    ∀ p∈P, ¬(p:ℤ) ∣ t+n := by
  intro p hp
  by_cases he : p∈E
  · exact outside p he
  · obtain ⟨factor,spared⟩ := middle p hp he
    exact escape factor center spared

end PhasePrimorielle687
#print axioms PhasePrimorielle687.aligned
#print axioms PhasePrimorielle687.escape
#print axioms PhasePrimorielle687.hole
