import Mathlib.Tactic

namespace MoyenneSpectrale687
open Finset

/-- In the prime-field application G is its multiplicative group.
Each nonconstant frequency sees every nonconstant frequency once. -/
theorem mix {G : Type*} [Group G] [Fintype G] (U V : G → ℝ) :
    (∑ h : G, ∑ l : G, U l * V (h*l)) = (∑ l : G, U l)*(∑ r : G, V r) := by
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight l) _ _ (fun _ => rfl)

/-- Sum a worst-phase bound after Fourier inversion. The phase may
depend on the period; no exchange of a maximum and an average is used. -/
theorem error_budget {G : Type*} [Group G] [Fintype G]
    (err U V : G → ℝ) (p base : ℝ)
    (bound : ∀ h, p*err h ≤ base + ∑ l : G, U l * V (h*l)) :
    p*(∑ h : G, err h) ≤ Fintype.card G * base + (∑ l : G, U l)*(∑ r : G, V r) := by
  calc
    _ = ∑ h : G, p*err h := mul_sum ..
    _ ≤ ∑ h : G, (base+∑ l : G, U l * V (h*l)) := sum_le_sum fun h _ => bound h
    _ = _ := by rw [sum_add_distrib,mix]; simp

/-- Cauchy--Schwarz for the Fourier coefficients of the two intervals
forming a smoothing function. Use Parseval for their squared norms. -/
theorem smoothing_norm {ι : Type*} (T : Finset ι) (U V : ι → ℝ)
    (p J b : ℝ) (pb : 0≤p*b) (first : ∑ i ∈ T, U i^2 ≤ p*J)
    (second : ∑ i ∈ T, V i^2 ≤ p*b) :
    (∑ i ∈ T, U i*V i)^2 ≤ p^2*J*b := by
  have nonneg : 0 ≤ ∑ i ∈ T, U i^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ i ∈ T, U i^2) * ∑ i ∈ T, V i^2 := sum_mul_sq_le_sq_mul_sq T U V
    _ ≤ (∑ i ∈ T, U i^2)*(p*b) := mul_le_mul_of_nonneg_left second nonneg
    _ ≤ (p*J)*(p*b) := mul_le_mul_of_nonneg_right first pb
    _ = _ := by ring

end MoyenneSpectrale687
#print axioms MoyenneSpectrale687.mix
#print axioms MoyenneSpectrale687.error_budget
#print axioms MoyenneSpectrale687.smoothing_norm
