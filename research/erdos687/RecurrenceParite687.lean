import MasseParite687

namespace RecurrenceParite687
open Set MeasureTheory MasseParite687 OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission

theorem continuous_mass (k : ℕ) : Continuous (unitMass k) := by
  have c (S : ℝ) : Continuous (fun b => scalarTailMass k S b) :=
    (scalarTailMass_continuous k).comp (by fun_prop : Continuous (fun b : ℝ => (S,b)))
  have e := funext (fun b => (second_difference k (le_refl (0:ℝ)) b).symm)
  rw [e]
  exact (((c _).sub (continuous_const.mul (c _))).add (c _)).div_const 2

theorem step (k : ℕ) {b : ℝ} (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    unitMass (k+1) b = ∫ x : ℝ in 1..b, unitMass k x / max 1 x := by
  let f (a x : ℝ) := scalarTailMass k (a+x) x / x
  have c (a : ℝ) : IntervalIntegrable (f a) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    have ca : Continuous (fun x : ℝ => scalarTailMass k (a+x) x) :=
      (scalarTailMass_continuous k).comp (by fun_prop : Continuous (fun x : ℝ => (a+x,x)))
    apply ca.continuousOn.div continuousOn_id
    intro x hx
    rw [uIcc_of_le h1] at hx
    exact (zero_lt_one.trans_le hx.1).ne'
  rw [← second_difference (k+1) (le_refl (0:ℝ)) b]
  norm_num only [zero_add]
  rw [scalarTailMass_succ _ (by norm_num : (0:ℝ) ≤ 4) h1 h2,
      scalarTailMass_succ _ (by norm_num : (0:ℝ) ≤ 2) h1 h2,
      scalarTailMass_succ _ (le_refl (0:ℝ)) h1 h2]
  change ((∫ x in 1..b, f 4 x) - 2*(∫ x in 1..b, f 2 x) + (∫ x in 1..b, f 0 x))/2 = _
  have diff : IntervalIntegrable (fun x => f 4 x-2*f 2 x) volume 1 b :=
    (c 4).sub ((c 2).const_mul 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (c 4) ((c 2).const_mul 2),
      ← intervalIntegral.integral_add diff (c 0),
      ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le h1] at hx
  change (f 4 x - 2*f 2 x + f 0 x)/2 = unitMass k x / max 1 x
  rw [max_eq_right hx.1, ← second_difference k (zero_le_one.trans hx.1) x]
  simp only [f, zero_add, add_comm (4:ℝ) x, add_comm (2:ℝ) x]
  ring

theorem pair (k : ℕ) {b : ℝ} (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    b * unitMass (k+1) b = ∫ t : ℝ in 1..b, unitMass (k+1) t + unitMass k t := by
  let g (x : ℝ) := unitMass k x / max 1 x
  have cg : Continuous g := (continuous_mass k).div (continuous_const.max continuous_id)
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  have deriv (t : ℝ) (ht : t ∈ uIcc (1:ℝ) b) :
      HasDerivAt (fun u : ℝ => u*(∫ x in 1..u, g x)) (unitMass (k+1) t + unitMass k t) t := by
    rw [uIcc_of_le h1] at ht
    have d := (hasDerivAt_id' t).mul (intervalIntegral.integral_hasDerivAt_right
      (cg.intervalIntegrable (μ := volume) 1 t) cg.stronglyMeasurable.stronglyMeasurableAtFilter
      cg.continuousAt)
    convert d using 1
    rw [step k ht.1 (ht.2.trans h2)]
    dsimp [g]
    rw [max_eq_right ht.1]
    field_simp [(zero_lt_one.trans_le ht.1).ne']
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (((continuous_mass (k+1)).add (continuous_mass k)).intervalIntegrable _ _),
    step k h1 h2]
  simp [g]

end RecurrenceParite687
#print axioms RecurrenceParite687.pair
