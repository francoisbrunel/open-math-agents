import GrillesDickman687
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace MasseGrilles687
open Set Filter MeasureTheory OAI.Erdos970 NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay
open Erdos970Dependency.StandardBoundary
open scoped Topology BigOperators

noncomputable def total := ∫ t in Ioi (0:ℝ), rho t

private theorem rectangles (q : ℝ) (hq : 0 < q) (k : ℕ) :
    (∑ i ∈ Finset.range k, rho (((i+1:ℕ):ℝ)/q)) ≤ q*(∫ t in 0..(k:ℝ)/q, rho t) ∧
    q*(∫ t in 0..(k:ℝ)/q, rho t) ≤ ∑ i ∈ Finset.range k, rho ((i:ℝ)/q) := by
  let f := fun t : ℝ => rho (t/q)
  have mono : Antitone f := fun _ _ h => rho_antitone (div_le_div_of_nonneg_right h hq.le)
  have a := AntitoneOn.sum_le_integral (a := k) (x₀ := (0:ℝ)) (mono.antitoneOn _)
  have b := AntitoneOn.integral_le_sum (a := k) (x₀ := (0:ℝ)) (mono.antitoneOn _)
  simpa only [f,zero_add,intervalIntegral.integral_comp_div rho hq.ne',zero_div,smul_eq_mul]
    using And.intro a b

private theorem converge (q : ℝ) (hq : 0 < q) :
    Tendsto (fun k : ℕ => q*(∫ t in 0..(k:ℝ)/q, rho t)) atTop (𝓝 (q*total)) := by
  have ir : IntegrableOn rho (Ioi 0) := by
    simpa only [pow_zero,one_mul] using rho_moment_integrable 0
  exact (intervalIntegral_tendsto_integral_Ioi 0 ir
    (tendsto_natCast_atTop_atTop.atTop_div_const hq)).const_mul q

theorem enclosure {n : ℕ} (hn : 0 < n) (r : ℕ → ℝ) {v : ℝ}
    (sum : HasSum r v) (sand : ∀ k : ℕ, rho ((k:ℝ)/n) ≤ r k ∧ r k ≤ rho (((k+1:ℕ):ℝ)/(n+1))) :
    (n:ℝ)*total ≤ v ∧ v ≤ ((n:ℝ)+1)*total := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have np' : 0 < (n:ℝ)+1 := by positivity
  constructor
  · apply le_of_tendsto_of_tendsto' (converge n np) sum.tendsto_sum_nat
    intro k
    exact (rectangles n np k).2.trans (Finset.sum_le_sum fun i _ => (sand i).1)
  · apply le_of_tendsto_of_tendsto' sum.tendsto_sum_nat (converge _ np')
    intro k
    exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.range k) => (sand i).2).trans
      (rectangles _ np' k).1

theorem identify (bounds : ∀ n : ℕ, 0 < n →
    (n:ℝ)*total ≤ Real.exp (harmonic n:ℝ) ∧ Real.exp (harmonic n:ℝ) ≤ ((n:ℝ)+1)*total) :
    total = Real.exp Real.eulerMascheroniConstant := by
  have lo := Real.continuous_exp.continuousAt.tendsto.comp Real.tendsto_harmonic_sub_log
  have hi := Real.continuous_exp.continuousAt.tendsto.comp Real.tendsto_harmonic_sub_log_add_one
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds lo
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    change total ≤ Real.exp ((harmonic n:ℝ)-Real.log n)
    rw [Real.exp_sub,Real.exp_log hp,le_div_iff₀ hp,mul_comm]
    exact (bounds n hn).1
  · apply le_of_tendsto_of_tendsto hi tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < (n:ℝ)+1 := by positivity
    change Real.exp ((harmonic n:ℝ)-Real.log ((n:ℝ)+1)) ≤ total
    rw [Real.exp_sub,Real.exp_log hp,div_le_iff₀ hp,mul_comm]
    exact (bounds n hn).2

end MasseGrilles687

#print axioms MasseGrilles687.enclosure
#print axioms MasseGrilles687.identify
