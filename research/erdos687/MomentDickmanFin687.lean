import MomentsDickman687

namespace MomentDickmanFin687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay
open Erdos970Dependency.StandardBoundary MomentsDickman687
open scoped BigOperators

private noncomputable def coeff : Fin 14 → ℝ :=
  ![(999917816020770556:ℝ),
    (-997991695937314324:ℝ),
    (981289015656821016:ℝ),
    (-911642006516963140:ℝ),
    (746731365897554732:ℝ),
    (-502926023002985868:ℝ),
    (264626036440501607:ℝ),
    (-105218871939175503:ℝ),
    (30848299082078653:ℝ),
    (-6504142564094693:ℝ),
    (952809757794688:ℝ),
    (-91605489199028:ℝ),
    (5177689790348:ℝ),
    (-130004955844:ℝ)]

/-- A rational degree-six test for the Stieltjes moment at -1. -/
theorem bound : (∫ t in Ioi (0:ℝ), rho t) ≤ 1781093/1000000 := by
  let P (t : ℝ) := 990934462 - 884701380*t^1 + 585920846*t^2 - 245827671*t^3 + 59267269*t^4 - 7360308*t^5 + 360562*t^6
  let B (t : ℝ) := ∑ j : Fin 14, coeff j*(t^(j:ℕ)*rho t)
  have terms (i : Fin 14) : IntegrableOn (fun t : ℝ => coeff i*(t^(i:ℕ)*rho t)) (Ioi 0) :=
    (rho_moment_integrable i.val).const_mul _
  have hB : IntegrableOn B (Ioi 0) := integrable_finsetSum _ (fun j _ => terms j)
  have point (t : ℝ) (ht : 0<t) : B t ≤ 10^18*(rho t/(t+1)) := by
    have id : 10^18*rho t-(t+1)*B t=(10^9-(t+1)*P t)^2*rho t := by
      simp [B,P,coeff,Fin.sum_univ_succ]
      <;> ring
    have non := mul_nonneg (sq_nonneg (10^9-(t+1)*P t)) (rho_nonneg t)
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [id,non,show B t*(t+1)=(t+1)*B t by ring]
  have h := integral_mono_ae hB (rho_quotient_integral.1.const_mul (10^18))
    (ae_restrict_of_forall_mem measurableSet_Ioi point)
  change (∫ t in Ioi (0:ℝ), ∑ j : Fin 14, coeff j*(t^(j:ℕ)*rho t)) ≤
    ∫ t in Ioi (0:ℝ), 10^18*(rho t/(t+1)) at h
  rw [integral_finsetSum _ (fun j _ => terms j),integral_const_mul,rho_quotient_integral.2] at h
  simp_rw [integral_const_mul] at h
  change (∑ j : Fin 14, coeff j*mass j.val) ≤ 10^18*1 at h
  norm_num [coeff,Fin.sum_univ_succ] at h
  have m1 := recurrence 1
  norm_num [Finset.sum_range_succ,Nat.choose] at m1
  have m2 := recurrence 2
  norm_num [Finset.sum_range_succ,Nat.choose] at m2
  have m3 := recurrence 3
  norm_num [Finset.sum_range_succ,Nat.choose] at m3
  have m4 := recurrence 4
  norm_num [Finset.sum_range_succ,Nat.choose] at m4
  have m5 := recurrence 5
  norm_num [Finset.sum_range_succ,Nat.choose] at m5
  have m6 := recurrence 6
  norm_num [Finset.sum_range_succ,Nat.choose] at m6
  have m7 := recurrence 7
  norm_num [Finset.sum_range_succ,Nat.choose] at m7
  have m8 := recurrence 8
  norm_num [Finset.sum_range_succ,Nat.choose] at m8
  have m9 := recurrence 9
  norm_num [Finset.sum_range_succ,Nat.choose] at m9
  have m10 := recurrence 10
  norm_num [Finset.sum_range_succ,Nat.choose] at m10
  have m11 := recurrence 11
  norm_num [Finset.sum_range_succ,Nat.choose] at m11
  have m12 := recurrence 12
  norm_num [Finset.sum_range_succ,Nat.choose] at m12
  have m13 := recurrence 13
  norm_num [Finset.sum_range_succ,Nat.choose] at m13
  have base : mass 0 = ∫ t in Ioi (0:ℝ), rho t := by simp [mass]
  linarith only [h,base,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13]

end MomentDickmanFin687
#print axioms MomentDickmanFin687.bound
