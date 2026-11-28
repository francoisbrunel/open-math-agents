import OAI.NumberTheory.Jacobsthal.Renewal.DickmanMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace MomentsDickman687
open Set Filter MeasureTheory OAI.Erdos970 NumberTheoryLean.Dickman
open Erdos970Dependency.StandardBoundary
open scoped Topology BigOperators

noncomputable def mass (n : ℕ) := ∫ t in Ioi (0:ℝ), t^n*rho t

theorem recurrence (n : ℕ) :
    (n+1:ℝ)*mass n = ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*mass j := by
  let p := fun x : ℝ => (x+1)^n*rho x
  have poly (x : ℝ) : p x = ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(x^j*rho x) := by
    dsimp only [p]
    rw [add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [one_pow,mul_one]
    ring
  have terms (j : ℕ) : IntegrableOn (fun x : ℝ => (n.choose j:ℝ)*(x^j*rho x)) (Ioi 0) :=
    (rho_moment_integrable j).const_mul _
  have hp : IntegrableOn p (Ioi 0) := by
    simp_rw [show p = fun x => ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(x^j*rho x)
      from funext poly]
    exact integrable_finsetSum _ (fun j _ => terms j)
  have equiv := halfline_shift 1 (-1) p
  have he (x : ℝ) : p (x + -1) = x^n*rho (x-1) := by simp [p,sub_eq_add_neg]
  simp only [show (1:ℝ) + -1 = 0 by norm_num,he] at equiv
  have prodI := (rho_moment_integrable n).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  have shifted := equiv.2.mp hp
  have deriv (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : HasDerivAt (fun t => t^(n+1)*rho t)
      (((n:ℝ)+1)*(x^n*rho x)-x^n*rho (x-1)) x := by
    have hh := ((hasDerivAt_id x).pow (n+1)).mul (rho_hasDerivAt hx)
    convert! hh using 1
    change 1 < x at hx
    simp [pow_succ,Nat.cast_add]
    field_simp [show x ≠ 0 by linarith]
    <;> ring
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuous_id.pow (n+1)).mul rho_continuous).continuousWithinAt)
    deriv ((prodI.const_mul ((n:ℝ)+1)).sub shifted) (rho_moment_tendsto_zero (n+1))
  rw [integral_sub (prodI.const_mul _) shifted,integral_const_mul,← equiv.1] at hi
  have base : (∫ x : ℝ in 0..1, x^n*rho x) = 1/((n:ℝ)+1) := by
    calc
      _ = ∫ x : ℝ in 0..1, x^n := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
        simp only [rho_initial hx.2,mul_one]
      _ = _ := by simp [integral_pow]
  have splitI := intervalIntegral.integral_Ioi_sub_Ioi (rho_moment_integrable n)
    (by norm_num : (0:ℝ) ≤ 1)
  rw [base] at splitI
  have calcP : (∫ x in Ioi (0:ℝ), p x) =
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*mass j := by
    simp_rw [poly]
    rw [integral_finsetSum _ (fun j _ => terms j)]
    simp only [integral_const_mul,mass]
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq,rho_initial (by norm_num : (1:ℝ) ≤ 1),one_pow,mul_one,zero_sub] at hi
  have nz : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [nz] at splitI
  rw [← calcP]
  unfold mass
  nlinarith only [hi,splitI]

end MomentsDickman687

#print axioms MomentsDickman687.recurrence
