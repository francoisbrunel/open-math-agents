import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference

/-! Earlier gated steps are unrestricted on the support of the final two gates. -/
namespace OAI.Erdos970.PortesExactes687
open Set MeasureTheory NumberTheoryLean.FinitePathGeometry
open ErdosContinuousOmission ErdosContinuousBoundary ErdosOmissionTail ErdosOmissionBindings

private def Low (H : Profile) : Prop := ∀ i r b, r ≤ 4 → H i r b = 0

private theorem low_terminal : Low (gateIterate 2 omissionForce) := by
  intro i r b hr
  cases i with
  | even => exact (omission_wrong_parity_zero 1).1 r b
  | odd =>
    have cut : upperCutoff .odd r b = 1 := by
      apply max_eq_left
      exact (min_le_right _ _).trans (by linarith)
    change (∫ x : ℝ in 1..upperCutoff .odd r b, _) = 0
    rw [cut, intervalIntegral.integral_same]

private theorem free_low {H : Profile} (low : Low H) : Low (freeGate H) := by
  intro i r b hr
  unfold freeGate
  calc
    _ = ∫ _x : ℝ in 1..baseCutoff b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (baseCutoff_bounds b).1] at hx
      change H i.flip (r-x) x / max 1 x = 0
      rw [low _ _ _ (by linarith [hx.1]), zero_div]
    _ = 0 := by simp

private theorem gate_eq_free {H : Profile} (hc : JointContinuous H) (low : Low H) :
    gate H = freeGate H := by
  funext i r b
  cases i with
  | even => rfl
  | odd =>
    by_cases full : upperCutoff .odd r b = baseCutoff b
    · simp only [gate, freeGate, full]
    have smaller : (r-2)/2 ≤ upperCutoff .odd r b := by
      by_cases inside : (r-2)/2 ≤ min 2 b
      · simpa [upperCutoff,min_eq_right inside] using le_max_right (1:ℝ) ((r-2)/2)
      · exact False.elim (full (by simp [upperCutoff,baseCutoff,min_eq_left (le_of_not_ge inside)]))
    have upper := cutoff_le_base .odd r b
    have continuous := gate_integrand_continuous hc .odd r
    have add := intervalIntegral.integral_add_adjacent_intervals
      (continuous.intervalIntegrable (μ := volume) 1 (upperCutoff .odd r b))
      (continuous.intervalIntegrable (μ := volume) (upperCutoff .odd r b) (baseCutoff b))
    have zero : (∫ x : ℝ in upperCutoff .odd r b..baseCutoff b,
        H Side.odd.flip (r-x) x/(max 1 x))=0 := by
      calc
        _ = ∫ _x : ℝ in upperCutoff .odd r b..baseCutoff b, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le upper] at hx
          change H Side.odd.flip (r-x) x / max 1 x = 0
          rw [low _ _ _ (by linarith [hx.1,hx.2,(baseCutoff_bounds b).2]),zero_div]
        _ = 0 := by simp
    rw [zero,add_zero] at add
    exact add

theorem exact_prefix (k : ℕ) :
    gateIterate (k+2) omissionForce = freeGateIterate k (gateIterate 2 omissionForce) := by
  have support (n : ℕ) : Low (freeGateIterate n (gateIterate 2 omissionForce)) := by
    induction n with
    | zero => exact low_terminal
    | succ n ih => exact free_low ih
  induction k with
  | zero => rfl
  | succ k ih =>
    change gate (gateIterate (k+2) omissionForce) = freeGate (freeGateIterate k (gateIterate 2 omissionForce))
    rw [ih, gate_eq_free (freeGateIterate_continuous (gateIterate_continuous omissionForce_continuous 2) k) (support k)]

theorem scalar_low (k : ℕ) {r b : ℝ} (hr : r ≤ 4) :
    scalarFreeIterate k terminalBlock r b = 0 := by
  have support (n : ℕ) : Low (freeGateIterate n (gateIterate 2 omissionForce)) := by
    induction n with
    | zero => exact low_terminal
    | succ n ih => exact free_low ih
  have h := actual_free_total k r b
  rw [support k .even r b hr, support k .odd r b hr, add_zero] at h
  exact h.symm

theorem density_exact (k : ℕ) (y : ℝ) :
    combinedDensity (k+2) y =
      2*(y^2 - (if k%2=1 then 1 else 0)) * scalarFreeIterate k terminalBlock (2*y+2) 2 := by
  have sum := actual_free_total k (2*y+2) 2
  rw [← exact_prefix k] at sum
  by_cases hy : 1 < y
  · obtain ⟨m,hm | hm⟩ : ∃ m : ℕ, k=2*m ∨ k=2*m+1 := ⟨k/2, by omega⟩
    · have z := (omission_wrong_parity_zero (m+1)).1 (2*y+2) 2
      rw [show 2*(m+1)=k+2 by omega] at z
      simp only [z,zero_add] at sum
      simp [combinedDensity,hy,omissionDensity,sourceWeight,z,sum,show k%2≠1 by omega]
      <;> ring
    · have z := (omission_wrong_parity_zero (m+1)).2 (2*y+2) 2
      rw [show 2*(m+1)+1=k+2 by omega] at z
      simp only [z,add_zero] at sum
      simp [combinedDensity,hy,omissionDensity,sourceWeight,z,sum,show k%2=1 by omega]
      <;> ring
  · have support (n : ℕ) : Low (freeGateIterate n (gateIterate 2 omissionForce)) := by
      induction n with
      | zero => exact low_terminal
      | succ n ih => exact free_low ih
    have z (i : Side) : gateIterate (k+2) omissionForce i (2*y+2) 2 = 0 := by
      rw [exact_prefix]
      exact support k i _ _ (by linarith)
    simp only [z,add_zero] at sum
    simp [combinedDensity,hy,omissionDensity,z,← sum]

end OAI.Erdos970.PortesExactes687
#print axioms OAI.Erdos970.PortesExactes687.exact_prefix
#print axioms OAI.Erdos970.PortesExactes687.density_exact
