import ExposantLimite687

namespace StockFinalQuantifie687
open Filter GainVariable687 Transfert687 SurvieTotale687 OAI.Erdos970
open Erdos970Dependency.InvariantCostBound
open scoped BigOperators

/-- Count the vertices left after the added primes, retaining the entire
strict margin between the supply and the upper bound for deletions. -/
theorem after_band {b K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (stock : stockBound b d)
    (progression : progressionBound K d) :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ, (b-κ*d*K)*stockUnit d x ≤
      ((survivors x (length d x) a).card : ℝ) := by
  have inf := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  filter_upwards [stock,progression,TransfertLimite687.sharp_band hk hd hh,
    inf.eventually_ge_atTop 2] with x raw per band big
  intro a
  let z := ⌊top d x⌋₊
  let N := length d x
  let S := survivors z N a
  let P := x.primesLE \ z.primesLE
  have sub : remaining S P a ⊆ survivors x N a := by
    intro n hn
    obtain ⟨old,newer⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi,avoid⟩ := Finset.mem_filter.mp old
    refine Finset.mem_filter.mpr ⟨hi,fun p hp => ?_⟩
    by_cases early : p ∈ z.primesLE
    · exact avoid p early
    · exact newer p (Finset.mem_sdiff.mpr ⟨hp,early⟩)
  have count := (finite_loss S P a).trans
    (Nat.add_le_add_right (Finset.card_le_card sub) _)
  have countR : (S.card:ℝ) ≤ (survivors x N a).card + ∑ p ∈ P, (charge S a p : ℝ) := by
    exact_mod_cast count
  have Lp : 0 < Real.log (x:ℝ) := by change 2 ≤ Real.log (x:ℝ) at big; linarith
  have unit : 0 ≤ classUnit d x := div_nonneg (Nat.cast_nonneg _) Lp.le
  have loss : (∑ p ∈ P, (charge S a p : ℝ)) ≤ κ*d*K*stockUnit d x := calc
    _ ≤ ∑ p ∈ P, K*(classUnit d x/p) := Finset.sum_le_sum (per a)
    _ = K*classUnit d x*(∑ p ∈ P, (1:ℝ)/p) := by
      simp only [Finset.mul_sum,mul_one_div,mul_div_assoc]
    _ ≤ K*classUnit d x*(κ*d*Real.log (Real.log x)/Real.log x) :=
      mul_le_mul_of_nonneg_left band (mul_nonneg hK.le unit)
    _ = _ := by unfold stockUnit; ring
  have start : b*stockUnit d x ≤ S.card := raw a
  change _ ≤ ((survivors x N a).card : ℝ)
  linarith

/-- At the logarithmic exponent 2.128 one still has an explicit
positive multiple of the natural survivor scale. -/
theorem explicit :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ, (1/50000:ℝ)*stockUnit (8/125) x ≤
      ((survivors x (length (8/125) x) a).card : ℝ) := by
  have ratio : (2761:ℝ)/20000 < 2*ErdosBoundaryIntegral.signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [BorneCoefficientExact687.integral,BorneCout687.cost_bound]
  have root : (2561:ℝ)/20000 < rootCoefficient687 := by
    unfold rootCoefficient687; linarith
  let r := (99999:ℝ)/100000
  let K := (2+1/100000:ℝ)*(1+1/100000)/(1-1/100000)
  have supply := StockAsymptotique687.stock (by norm_num : (0:ℝ)<2561/20000)
    (by norm_num [r] : 0<r) (by norm_num [r] : r<1)
    (BorneCoefficient687.source_of_lt (by norm_num) root)
    (by norm_num : (0:ℝ)<8/125) (by norm_num)
  have result := after_band (κ := 1+1/100000) (by norm_num)
    (by norm_num [K] : 0<K) (by norm_num) (by norm_num) supply
    (ProgressionParametree687.uniform_progression_with (θ := 1/100000) (η := 1/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have inf := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  filter_upwards [result,inf.eventually_ge_atTop 2] with x h hx
  intro a
  have big : 2 ≤ Real.log (x:ℝ) := hx
  have nL : 0 ≤ Real.log (x:ℝ) := by linarith
  have nn : 0 ≤ stockUnit (8/125) x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) nL)
      (div_nonneg (Real.log_nonneg (by linarith)) nL)
  exact (mul_le_mul_of_nonneg_right (by norm_num [r,K]) nn).trans (h a)

end StockFinalQuantifie687

#print axioms StockFinalQuantifie687.explicit
