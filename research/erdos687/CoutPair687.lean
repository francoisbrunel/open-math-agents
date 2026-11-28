import ExposantLimite687

namespace CoutPair687
open Set MeasureTheory Filter OAI.Erdos970
open NumberTheoryLean NumberTheoryLean.BuchstabBridge NumberTheoryLean.DerivativeWeights
open NumberTheoryLean.FinitePathGeometry Erdos970Dependency.InvariantDensities
open Erdos970Dependency.InvariantCostBound Erdos970Dependency.DeficitIntegralValues
open scoped Asymptotics

private noncomputable def gain (s : ℝ) := sieveA*(4-s)/(4*(s+1)*(s-1))
private noncomputable def saved := (Ioc (2:ℝ) 4).indicator gain

private theorem comparison (s : ℝ) : evenCost s + saved s ≤ evenMajor s := by
  by_cases mem : s ∈ Ioc (2:ℝ) 4
  · have hs : 2 < s := mem.1
    have top : s ≤ 4 := mem.2
    have sp : 0 < s := by linarith
    have op : 0 < s-1 := by linarith
    have ap : 0 < sieveA := by
      simpa [phiOdd_initial (s := 1) (by norm_num)] using phiOdd_pos 1
    have hlog := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show 1 ≤ s-1 by linarith))
    rw [Real.sinh_eq,Real.exp_neg,Real.exp_log op] at hlog
    have lower : sieveA*(s*(4-s)/(2*(s-1))) ≤ phiEven s := calc
      _ = sieveA*(s/(s-1)-((s-1)-(s-1)⁻¹)/2) := by field_simp; ring
      _ ≤ _ := by
        rw [phiEven_explicit (by linarith) top,evenInitial]
        exact mul_le_mul_of_nonneg_left (by linarith) ap.le
    have hg : 1/(2*s*(s+1)) ≤ 1/s-cost s := calc
      _ = 1/s-(2*s+1)/(2*s*(s+1)) := by field_simp; ring
      _ ≤ _ := by linarith only [CoutRenouvellement687.cost_trapezoid sp]
    have group : gain s ≤ phiEven s*(1/s-cost s) := calc
      _ = (sieveA*(s*(4-s)/(2*(s-1))))*(1/(2*s*(s+1))) := by unfold gain; field_simp; ring
      _ ≤ _ := mul_le_mul lower hg (by positivity) (phiEven_pos (by linarith)).le
    have dom : s ∈ Ici (2:ℝ) := hs.le
    have ref : evenMajor s = phiEven s*(1/s) := by
      rw [evenMajor,indicator_of_mem dom,phiEven_eq_deficits hs.le]
      field_simp
    rw [ref,evenCost,evenDensity,indicator_of_mem dom,saved,indicator_of_mem mem]
    linarith only [group]
  · simpa [saved,indicator_of_notMem mem] using evenCost_le_major s

private theorem interval_gain : IntervalIntegrable gain volume 2 4 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)] at hx
  have hp : 0 < x-1 := by linarith [hx.1]
  have hq : 0 < x+1 := by linarith
  have den : 4*(x+1)*(x-1) ≠ 0 := (mul_pos (mul_pos (by norm_num) hq) hp).ne'
  unfold gain
  fun_prop (disch := first | exact den | positivity)

private theorem area : (9/100:ℝ)*sieveA ≤ ∫ s, saved s := by
  have ig := interval_gain
  rw [saved,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  have hd (x : ℝ) (hx : x ∈ uIcc (2:ℝ) 4) :
      HasDerivAt (fun u => sieveA*(3*Real.log (u-1)-5*Real.log (u+1))/8) (gain x) x := by
    rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)] at hx
    have hp : 0 < x-1 := by linarith [hx.1]
    have hq : 0 < x+1 := by linarith
    convert! ((((hasDerivAt_id' x).sub_const 1).log hp.ne' |>.const_mul 3).sub
      (((hasDerivAt_id' x).add_const 1).log hq.ne' |>.const_mul 5) |>.const_mul sieveA
      |>.div_const 8) using 1 <;> simp [gain] <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ig]
  norm_num only [show (4:ℝ)-1=3 by norm_num,show (2:ℝ)-1=1 by norm_num,
    show (4:ℝ)+1=5 by norm_num,show (2:ℝ)+1=3 by norm_num,Real.log_one,mul_zero]
  have a := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  have b := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)
  norm_num at a b
  have e : Real.log (3/2:ℝ) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have f : Real.log (6/5:ℝ) = Real.log 2+Real.log 3-Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (6:ℝ)=2*3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have numeric : (72/100:ℝ) ≤ 8*Real.log 3-5*Real.log 5 := by
    linarith only [a,b,e,f,Real.log_two_lt_d9]
  have ap : 0 < sieveA := by simpa [phiOdd_initial (s := 1) (by norm_num)] using phiOdd_pos 1
  linarith only [mul_le_mul_of_nonneg_left numeric ap.le]

theorem cost_bound : costMass ≤ 4877/1000 := by
  have si : Integrable saved := (integrable_indicator_iff measurableSet_Ioc).mpr interval_gain.1
  have h := integral_mono (evenCost_integrable.add si) evenMajor_integrable comparison
  change (∫ s, evenCost s + saved s) ≤ ∫ s, evenMajor s at h
  rw [integral_add evenCost_integrable si,evenMajor,integral_indicator measurableSet_Ici,
    even_majorant_integral.2] at h
  have bound : sieveA < 18/5 := by
    change 2*Real.exp Real.eulerMascheroniConstant < 18/5
    linarith only [BorneCout687.exp_gamma]
  unfold costMass
  linarith only [h,area,CoutRenouvellement687.odd_cost_reduced,bound]

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+137/1000:ℝ)) := by
  apply ExposantLimite687.upper_of_lt (by norm_num) (by norm_num)
  have ratio : (147:ℝ)/1000 < 2*ErdosBoundaryIntegral.signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [BorneCoefficientExact687.integral,cost_bound]
  unfold rootCoefficient687
  linarith

end CoutPair687

#print axioms CoutPair687.upper
