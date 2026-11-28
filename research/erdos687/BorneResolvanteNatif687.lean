import BorneCoefficientNatif687
import SerieResolueNatif687

namespace BorneResolvante687
open Filter OAI.Erdos970 ErdosBoundaryIntegral Erdos970Dependency.InvariantCostBound
open scoped Asymptotics

theorem upper {d u M : ℝ} (hd : 0 < d) (hhalf : d ≤ 1/2)
    (hM : costMass ≤ M) (hu : 0 < u)
    (hnum : u*M ≤ 2*(341/1000)) (hroom : (21/20)*d*(9/4) < (9801/10100)*(u-1/100)) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
        (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+2*d)) := by
  have ratio : u < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left hM hu.le, hnum, SerieResolue687.integral_lower]
  have root : u-1/100 < rootCoefficient687 := by unfold rootCoefficient687; linarith only [ratio]
  apply BorneCoefficient687.from_limit hd hhalf
  linarith only [root,hroom]

theorem upper_61 : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+61/1000:ℝ)) := by
  have bound := upper (d := 61/2000) (u := 341/4000)
    (by norm_num) (by norm_num) ErdosPositiveReference.costMass_lt_eight.le
    (by norm_num) (by norm_num) (by norm_num)
  convert bound using 1 <;> norm_num

end BorneResolvante687
#print axioms BorneResolvante687.upper_61
