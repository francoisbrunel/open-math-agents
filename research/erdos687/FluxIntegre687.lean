import CoutRenouvellement687

namespace FluxIntegre687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean
open NumberTheoryLean.DerivativeWeights Erdos970Dependency.InvariantDensities
open Erdos970Dependency.InvariantFiniteness

theorem even {s : ℝ} (hs : 2 ≤ s) : (s-2)*phiEven s =
    (∫ t in (2:ℝ)..s, evenDensity t) - ∫ t in (1:ℝ)..s-1, oddDensity t := by
  have hi : Integrable (fun t : ℝ => oddDensity (t-1)) := oddDensity_integrable.comp_sub_right 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (f := fun t : ℝ => (t-2)*phiEven t)
    (fun t ht => ((continuousAt_id.sub continuousAt_const).mul
      (phiEven_continuousAt (by linarith [ht.1]))).continuousWithinAt)
    (fun t ht => CoutRenouvellement687.even_flux ht.1)
    (evenDensity_integrable.sub hi).intervalIntegrable
  rw [intervalIntegral.integral_sub evenDensity_integrable.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right] at h
  norm_num only [sub_self,zero_mul,sub_zero,show (2:ℝ)-1=1 by norm_num] at h
  exact h.symm

theorem odd {s : ℝ} (hs : 1 ≤ s) : (s-2+1/s)*phiOdd s =
    (∫ t in (1:ℝ)..s, oddDensity t) - ∫ t in (0:ℝ)..s-1, evenDensity t := by
  let G := fun t : ℝ => (t-2+1/t)*phiOdd t
  let d := fun t : ℝ => oddDensity t-evenDensity (t-1)
  have hi : Integrable (fun t : ℝ => evenDensity (t-1)) := evenDensity_integrable.comp_sub_right 1
  have ider : Integrable d := oddDensity_integrable.sub hi
  have part {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (side : b ≤ 3 ∨ 3 ≤ a) :
      (∫ t in a..b, d t) = G b-G a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    · intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (((continuousAt_id.sub continuousAt_const).add
        (continuousAt_const.div continuousAt_id ht0)).mul
        phiOdd_continuous.continuousAt).continuousWithinAt
    · intro t ht
      exact CoutRenouvellement687.odd_flux (by linarith [ht.1])
        (by rcases side with h|h <;> linarith [ht.1,ht.2])
    · exact ider.intervalIntegrable
  have total : (∫ t in (1:ℝ)..s, d t) = G s-G 1 := by
    rcases le_total s 3 with h|h
    · exact part le_rfl hs (Or.inl h)
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (ider.intervalIntegrable (a := (1:ℝ)) (b := 3)) (ider.intervalIntegrable (a := 3) (b := s)),
        part le_rfl (by norm_num : (1:ℝ) ≤ 3) (Or.inl le_rfl),
        part (by norm_num : (1:ℝ) ≤ 3) h (Or.inr le_rfl)]
      ring
  dsimp only [d,G] at total
  rw [intervalIntegral.integral_sub oddDensity_integrable.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right] at total
  norm_num at total
  simpa only [one_div] using total.symm

end FluxIntegre687

#print axioms FluxIntegre687.even
#print axioms FluxIntegre687.odd
