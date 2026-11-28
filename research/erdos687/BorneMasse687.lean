import MasseRenouvellement687
import MajorantDickman687
import ConstanteEuler687
import SurplusLibre687

namespace BorneMasse687
open Filter MeasureTheory Set OAI.Erdos970 NumberTheoryLean
open Erdos970Dependency.InvariantCostBound ErdosBoundaryIntegral
open scoped Asymptotics

theorem cost_bound : costMass ≤ 456963/100000 := by
  rw [MasseRenouvellement687.cost]
  unfold BuchstabBridge.sieveA
  have h := mul_le_mul_of_nonneg_left MajorantDickman687.bound
    (Real.exp_pos Real.eulerMascheroniConstant).le
  linarith only [h,ConstanteEuler687.exp_bound]

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+15727/100000:ℝ)) := by
  apply SurplusLibre687.upper_of_lt (by norm_num) (by norm_num)
  apply (lt_div_iff₀ costMass_pos).mpr
  have hI : (3593447:ℝ)/10000000 < signedCoefficientI := by
    rw [CoefficientExact687.coefficient]
    nlinarith only [Real.log_two_lt_d9,sq_nonneg (Real.log 2 - 693147/1000000)]
  linarith only [hI,cost_bound]

end BorneMasse687

#print axioms BorneMasse687.upper
