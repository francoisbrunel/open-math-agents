import MasseGrilles687
import SerieDickman687
import MasseRenouvellement687
import SurplusLibre687

namespace CoutFerme687
open Filter OAI.Erdos970 NumberTheoryLean
open Erdos970Dependency.InvariantCostBound
open scoped Asymptotics

theorem dickman : MasseGrilles687.total = Real.exp Real.eulerMascheroniConstant := by
  apply MasseGrilles687.identify
  intro n hn
  exact MasseGrilles687.enclosure hn (SerieDickman687.row n) (SerieDickman687.mass n)
    (GrillesDickman687.sandwich hn _ (SerieDickman687.initial n) (fun p => SerieDickman687.window n p hn))

theorem cost : costMass =
    4*(Real.exp Real.eulerMascheroniConstant)^2-4*Real.exp Real.eulerMascheroniConstant-1 := by
  rw [MasseRenouvellement687.cost,← MasseGrilles687.total,dickman]
  unfold BuchstabBridge.sieveA
  ring

theorem upper {s : ℝ} (hp : 0 < s) (hs : s ≤ 1)
    (h : s < 2*(47/24-3*Real.log 2+(Real.log 2)^2)/
      (4*(Real.exp Real.eulerMascheroniConstant)^2-4*Real.exp Real.eulerMascheroniConstant-1)) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+s)) := by
  apply SurplusLibre687.upper_of_lt hp hs
  simpa only [SurplusLibre687.limit,CoefficientExact687.coefficient,cost] using h

end CoutFerme687

#print axioms CoutFerme687.dickman
#print axioms CoutFerme687.upper
