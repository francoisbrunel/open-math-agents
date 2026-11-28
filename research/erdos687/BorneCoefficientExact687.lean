import BorneProgression687
import CoefficientExact687

namespace BorneCoefficientExact687
open Filter OAI.Erdos970 ErdosBoundaryIntegral Erdos970Dependency.InvariantCostBound
open scoped Asymptotics

theorem integral : (359:ℝ)/1000 < signedCoefficientI := by
  rw [CoefficientExact687.coefficient]
  nlinarith only [Real.log_two_lt_d9, sq_nonneg (Real.log 2 - 693/1000)]

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+124/1000:ℝ)) := by
  have ratio : (138:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [integral,BorneCout687.cost_bound]
  have root : (128:ℝ)/1000 < rootCoefficient687 := by
    unfold rootCoefficient687
    linarith only [ratio]
  have h := BorneProgression687.upper_of_root (d := 62/1000)
    (by norm_num) root (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

end BorneCoefficientExact687
#print axioms BorneCoefficientExact687.upper
