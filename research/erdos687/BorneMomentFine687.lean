import MomentDickmanFin687
import ConstanteHarmoniqueFine687
import BorneMasse687

namespace BorneMomentFine687
open Filter MeasureTheory Set OAI.Erdos970 NumberTheoryLean
open Erdos970Dependency.InvariantCostBound ErdosBoundaryIntegral
open scoped Asymptotics

theorem cost : costMass ≤ 11413609609/2500000000 := by
  rw [MasseRenouvellement687.cost]
  unfold BuchstabBridge.sieveA
  have h := mul_le_mul_of_nonneg_left MomentDickmanFin687.bound
    (Real.exp_pos Real.eulerMascheroniConstant).le
  linarith only [h,ConstanteHarmoniqueFine687.exp_bound]

/-- Unconditional estimate for the catalogue Y and arbitrary residue rows. -/
theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+157419/1000000:ℝ)) := by
  apply SurplusLibre687.upper_of_lt (by norm_num) (by norm_num)
  apply (lt_div_iff₀ costMass_pos).mpr
  have hI : (3593447:ℝ)/10000000 < signedCoefficientI := by
    rw [CoefficientExact687.coefficient]
    nlinarith only [Real.log_two_lt_d9,sq_nonneg (Real.log 2 - 693147/1000000)]
  linarith only [hI,cost]

end BorneMomentFine687
#print axioms BorneMomentFine687.upper
