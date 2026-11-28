import BorneCoutNatif687
import TransfertLimiteNatif687

namespace BorneTransfert687
open Filter OAI.Erdos970 ErdosBoundaryIntegral Erdos970Dependency.InvariantCostBound
open scoped Asymptotics

/-- The final-prime reciprocal sum permits every fixed multiplier
strictly above one. The source stock and progression bounds are unchanged. -/
theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+104/1000:ℝ)) := by
  have ratio : (131:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [SerieResolue687.integral_lower,BorneCout687.cost_bound]
  have root : (121:ℝ)/1000 < rootCoefficient687 := by
    unfold rootCoefficient687
    linarith only [ratio]
  have stock := BorneProduit687.stock (b := 121/1000) (d := 52/1000)
    (by norm_num) (BorneCoefficient687.source_of_lt (by norm_num) root) (by norm_num) (by norm_num)
  have bound := TransfertLimite687.transfer_with (κ := 10001/10000) (K := 9/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stock
    (ProgressionFine687.uniform_progression (by norm_num) (by norm_num))
  convert bound using 1 <;> norm_num

end BorneTransfert687
#print axioms BorneTransfert687.upper
