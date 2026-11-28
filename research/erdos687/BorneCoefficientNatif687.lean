import CoefficientNatif687
import TransfertLimiteNatif687
import BorneProduitNatif687

/-! Transfer the actual limiting root coefficient to the catalogue bound. -/
namespace BorneCoefficient687
open Filter BorneProduit687 GainVariable687 OAI.Erdos970
open scoped Asymptotics

theorem source_of_lt {b : ℝ} (pos : 0<b) (below : b<rootCoefficient687) :
    referenceStock b := by
  let u := (b+rootCoefficient687)/2
  have bu : b<u := by dsimp [u]; linarith
  have up := pos.trans bu
  have cap : u<rootCoefficient687 := by dsimp [u]; linarith
  have small : b/u < 1 := (div_lt_one up).mpr bu
  have src := SourcePubliee687.variable_cutoff u up cap (b/u) (div_pos pos up) small
  have cancel : (b/u)*(Real.exp Real.eulerMascheroniConstant*u) =
      Real.exp Real.eulerMascheroniConstant*b := by field_simp [up.ne']
  unfold referenceStock
  simpa only [cancel] using src

theorem from_limit {d : ℝ} (hd : 0<d) (hh : d ≤ 1/2)
    (room : (21/20)*d*(9/4) < (9801/10100)*rootCoefficient687) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+2*d)) := by
  let b := (((21/20)*d*(9/4))/(9801/10100)+rootCoefficient687)/2
  have cp := CoefficientNatif687.coefficient_lower
  have bp : 0<b := by dsimp [b]; linarith
  have cap : b<rootCoefficient687 := by dsimp [b]; linarith
  have strict : (21/20)*d*(9/4)<(9801/10100)*b := by dsimp [b]; linarith
  exact TransfertLimite687.transfer (by norm_num) hd hh strict
    (BorneProduit687.stock bp (source_of_lt bp cap) hd hh)
    (ProgressionFine687.uniform_progression hd hh)

theorem upper_three_hundredths : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+3/100:ℝ)) := by
  have room : (21/20:ℝ)*(3/200)*(9/4)<(9801/10100)*rootCoefficient687 := by
    linarith only [CoefficientNatif687.coefficient_lower]
  have h := from_limit (by norm_num) (by norm_num) room
  convert h using 1 <;> norm_num

end BorneCoefficient687
#print axioms BorneCoefficient687.from_limit
#print axioms BorneCoefficient687.upper_three_hundredths
