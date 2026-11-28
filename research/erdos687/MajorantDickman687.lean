import MomentsDickman687

namespace MajorantDickman687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay
open Erdos970Dependency.StandardBoundary MomentsDickman687
open scoped BigOperators

private noncomputable def coefficient : Fin 10 → ℝ := ![(999039:ℝ), (-984717:ℝ), (906370:ℝ), (-704002:ℝ), (416795:ℝ), (-174641:ℝ), (48940:ℝ), (-8608:ℝ), (852:ℝ), (-36:ℝ)]

/-- A rational certificate from the square of a fourth-degree polynomial. -/
theorem bound : (∫ t in Ioi (0:ℝ), rho t) ≤ 35000000/19647771 := by
  let P (t : ℝ) := 969-738*t+335*t^2-74*t^3+6*t^4
  let B (t : ℝ) := ∑ j : Fin 10, coefficient j*(t^(j:ℕ)*rho t)
  have terms (i : Fin 10) : IntegrableOn (fun t : ℝ => coefficient i*(t^(i:ℕ)*rho t)) (Ioi 0) :=
    (rho_moment_integrable i.val).const_mul _
  have hB : IntegrableOn B (Ioi 0) := integrable_finsetSum _ (fun j _ => terms j)
  have boundAt (t : ℝ) (ht : 0 < t) : B t ≤ 1000000*(rho t/(t+1)) := by
    have ident : 1000000*rho t - (t+1)*B t = (1000-(t+1)*P t)^2*rho t := by
      simp [B,P,coefficient,Fin.sum_univ_succ]
      <;> ring
    have sign := mul_nonneg (sq_nonneg (1000-(t+1)*P t)) (rho_nonneg t)
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [ident,sign,show B t*(t+1)=(t+1)*B t by ring]
  have hi := integral_mono_ae hB (rho_quotient_integral.1.const_mul 1000000)
    (ae_restrict_of_forall_mem measurableSet_Ioi boundAt)
  change (∫ t in Ioi (0:ℝ), ∑ j : Fin 10, coefficient j*(t^(j:ℕ)*rho t)) ≤
    ∫ t in Ioi (0:ℝ), 1000000*(rho t/(t+1)) at hi
  rw [integral_finsetSum _ (fun j _ => terms j),integral_const_mul,rho_quotient_integral.2] at hi
  simp_rw [integral_const_mul] at hi
  change (∑ j : Fin 10, coefficient j*mass j.val) ≤ 1000000*1 at hi
  norm_num [coefficient,Fin.sum_univ_succ] at hi
  have h1 := recurrence 1
  norm_num [Finset.sum_range_succ,Nat.choose] at h1
  have h2 := recurrence 2
  norm_num [Finset.sum_range_succ,Nat.choose] at h2
  have h3 := recurrence 3
  norm_num [Finset.sum_range_succ,Nat.choose] at h3
  have h4 := recurrence 4
  norm_num [Finset.sum_range_succ,Nat.choose] at h4
  have h5 := recurrence 5
  norm_num [Finset.sum_range_succ,Nat.choose] at h5
  have h6 := recurrence 6
  norm_num [Finset.sum_range_succ,Nat.choose] at h6
  have h7 := recurrence 7
  norm_num [Finset.sum_range_succ,Nat.choose] at h7
  have h8 := recurrence 8
  norm_num [Finset.sum_range_succ,Nat.choose] at h8
  have h9 := recurrence 9
  norm_num [Finset.sum_range_succ,Nat.choose] at h9
  have h0 : mass 0 = ∫ t in Ioi (0:ℝ), rho t := by simp [mass]
  linarith only [hi,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

end MajorantDickman687

#print axioms MajorantDickman687.bound
