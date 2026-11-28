import DecompositionCout687
import CoutFenetreIntegrale687

namespace MasseRenouvellement687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean FluxTotal687 DecompositionCout687
open NumberTheoryLean.NormalizedDeficits NumberTheoryLean.LinearSieveFunctions
open NumberTheoryLean.BuchstabBridge NumberTheoryLean.FinitePathGeometry
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
open Erdos970Dependency.DeficitIntegralValues

private theorem linear {a : ℝ} (b : ℝ) (v : ℝ → ℝ) (hv : IntegrableOn v (Ioi a))
    (hsv : IntegrableOn (fun t : ℝ => t*v t) (Ioi a)) :
    Integrable (band a (fun t => (t-b)*v t)) ∧
    (∫ t, band a (fun t => (t-b)*v t) t) =
      (∫ t in Ioi a, t*v t)-b*(∫ t in Ioi a, v t) := by
  have hi := hsv.sub (hv.const_mul b)
  simp only [band,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integrable_indicator_iff measurableSet_Ici,sub_mul]
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hi,by rw [integral_sub hsv (hv.const_mul b),integral_const_mul]⟩

theorem cost :
    costMass = 2*sieveA*(∫ t in Ioi (0:ℝ), Dickman.rho t) - 2*sieveA - 1 := by
  have low := weighted_integrals.1
  have high := weighted_integrals.2
  have low2 := low.mono_set (Ioi_subset_Ioi (by norm_num : (1:ℝ) ≤ 2))
  have a := linear 2 lowerDeficit lower_integral_two.1 low2
  have b := linear 2 upperDeficit upper_integral_one.1 high
  have c := linear 1 upperDeficit upper_integral_one.1 high
  have d := linear 1 lowerDeficit lower_integral_zero.1 lower_all
  have rem := MomentCout687.reciprocal
  have ri : Integrable remainder :=
    (integrable_indicator_iff measurableSet_Ici).mpr ((integrableOn_Ici_iff_integrableOn_Ioi).mpr rem.1)
  have re : (∫ t, remainder t) = sieveA-1 := by
    rw [remainder,band,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,rem.2]
  have ai : Integrable mainPart := a.1.add b.1
  have bi : Integrable shiftedPart := c.1.add d.1
  have profile (t : ℝ) : density t*Real.log ((t+1)/t) = evenCost t+oddCost t := by
    by_cases h : t=0
    · subst t
      norm_num [density,evenCost,oddCost,evenDensity,oddDensity,Set.indicator]
    · have ratio : (t+1)/t = 1+1/t := by field_simp [h]
      simp only [density,evenCost,oddCost,NumberTheoryLean.FinitePathGeometry.cost,ratio,add_mul]
  have hxc := CoutFenetreIntegrale687.exchange density (evenDensity_measurable.add oddDensity_measurable)
    (fun t => add_nonneg (evenDensity_nonneg t) (oddDensity_nonneg t))
    (fun t ht => by
      simp [density,evenDensity,oddDensity,Set.indicator,show ¬2 ≤ t by linarith,not_le.mpr ht])
    (by simp_rw [profile]; exact evenCost_integrable.add oddCost_integrable)
  simp_rw [profile,window,local_eq] at hxc
  have both : Integrable (fun t : ℝ => mainPart t + shiftedPart (t-1)) :=
    ai.add (bi.comp_sub_right 1)
  rw [integral_add evenCost_integrable oddCost_integrable,
    integral_add both ri, integral_add ai (bi.comp_sub_right 1),
    integral_sub_right_eq_self (μ := (volume : Measure ℝ)) shiftedPart 1,re] at hxc
  unfold mainPart shiftedPart at hxc
  rw [integral_add a.1 b.1,integral_add c.1 d.1,a.2,b.2,c.2,d.2,
    upper_integral_one.2,lower_integral_two.2,lower_integral_zero.2] at hxc
  have gap := MomentCout687.first_moment
  simp_rw [mul_add] at gap
  rw [integral_add low high] at gap
  have left (i j : ℝ) (order : i ≤ j) (top : j ≤ 2) :
      (∫ t in i..j, t*lowerDeficit t) = (j^2-i^2)/2 := by
    calc
      _ = ∫ t in i..j, t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le order] at ht
        simp [lowerDeficit,f_initial sieveA (ht.2.trans top)]
      _ = _ := by rw [integral_id] <;> ring
  have i0 := intervalIntegral.integral_Ioi_sub_Ioi lower_all (by norm_num : (0:ℝ) ≤ 1)
  have i1 := intervalIntegral.integral_Ioi_sub_Ioi low (by norm_num : (1:ℝ) ≤ 2)
  rw [left 0 1 (by norm_num) (by norm_num)] at i0
  rw [left 1 2 (by norm_num) le_rfl] at i1
  unfold costMass
  linarith only [hxc,i0,i1,gap]

end MasseRenouvellement687

#print axioms MasseRenouvellement687.cost
