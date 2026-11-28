import BorneCoutNatif687
import TransfertLimiteNatif687
import ProgressionParametree687

namespace BorneProgression687
open Filter OAI.Erdos970 ErdosBoundaryIntegral Erdos970Dependency.InvariantCostBound
open scoped Asymptotics

theorem upper_of_root {b d : ℝ} (bp : 0 < b) (src : b < rootCoefficient687)
    (hd : 0 < d) (hh : d ≤ 1/2)
    (room : (10001/10000)*d*((2+1/10000)*(1+1/10000)/(1-1/10000))
      < (9801/10100)*b) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+2*d)) := by
  exact TransfertLimite687.transfer_with (by norm_num : (1:ℝ) < 10001/10000)
    (by norm_num) hd hh room
    (BorneProduit687.stock bp (BorneCoefficient687.source_of_lt bp src) hd hh)
    (ProgressionParametree687.uniform_progression_with (θ := 1/10000) (η := 1/10000)
      (by norm_num) (by norm_num) (by norm_num) hd hh)

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+117/1000:ℝ)) := by
  have ratio : (131:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [SerieResolue687.integral_lower,BorneCout687.cost_bound]
  have root : (121:ℝ)/1000 < rootCoefficient687 := by
    unfold rootCoefficient687
    linarith only [ratio]
  have bound := upper_of_root (d := 117/2000) (by norm_num) root
    (by norm_num) (by norm_num) (by norm_num)
  convert bound using 1 <;> norm_num

end BorneProgression687
#print axioms BorneProgression687.upper
