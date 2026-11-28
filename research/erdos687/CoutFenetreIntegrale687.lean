import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace CoutFenetreIntegrale687
open Set MeasureTheory

/-- A logarithmic increment charges a density exactly its sliding
unit-interval mass, integrated against dt/t. -/
theorem exchange (D : ℝ → ℝ) (meas : Measurable D) (pos : ∀ s, 0 ≤ D s)
    (support : ∀ s < 1, D s = 0)
    (mass : Integrable (fun s => D s*Real.log ((s+1)/s))) :
    (∫ s, D s*Real.log ((s+1)/s)) =
      ∫ t, (∫ s in t-1..t, D s)/t := by
  let K (s t : ℝ) := (Icc s (s+1)).indicator (fun t => D s*t⁻¹) t
  have measurable : Measurable (Function.uncurry K) := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const 1))
    · exact (meas.comp measurable_fst).mul measurable_snd.inv
    · exact measurable_const
  have nonnegative (s t) : 0 ≤ K s t := by
    by_cases hs : s < 1
    · simp [K,support s hs]
    by_cases inI : t ∈ Icc s (s+1)
    · dsimp only [K]
      rw [indicator_of_mem inI]
      exact mul_nonneg (pos s) (inv_nonneg.mpr (by linarith [inI.1]))
    · simp [K,inI]
  have row (s : ℝ) : Integrable (K s) ∧ (∫ t, K s t) = D s*Real.log ((s+1)/s) := by
    by_cases hs : s < 1
    · simp [K,support s hs]
    have hp : 0 < s := by linarith
    have c : ContinuousOn (fun t : ℝ => D s*t⁻¹) (Icc s (s+1)) := by
      intro t ht
      exact (continuousAt_const.mul (continuousAt_id.inv₀ (by
        change t ≠ 0; linarith [ht.1]))).continuousWithinAt
    refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr c.integrableOn_Icc,?_⟩
    rw [show (∫ t, K s t) = ∫ t in Icc s (s+1), D s*t⁻¹ from integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : s ≤ s+1),
      intervalIntegral.integral_const_mul,integral_inv_of_pos hp (by linarith)]
  have joint : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply (integrable_prod_iff measurable.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun s => (row s).1),?_⟩
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (nonnegative _ _),
      (row _).2] using mass
  have col (t : ℝ) : (∫ s, K s t) = (∫ s in t-1..t, D s)/t := by
    have eqn (s : ℝ) : K s t = (Icc (t-1) t).indicator (fun s => D s*t⁻¹) s := by
      have iff : t ∈ Icc s (s+1) ↔ s ∈ Icc (t-1) t := by
        simp only [mem_Icc]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
      simp only [K,Set.indicator,iff]
    simp_rw [eqn]
    rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t-1 ≤ t),
      intervalIntegral.integral_mul_const,div_eq_mul_inv]
  simpa only [(row _).2,col] using integral_integral_swap joint

end CoutFenetreIntegrale687

#print axioms CoutFenetreIntegrale687.exchange
