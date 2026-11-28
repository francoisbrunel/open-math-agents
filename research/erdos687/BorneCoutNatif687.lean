import CoutRenouvellement687
import BorneResolvanteNatif687

namespace BorneCout687
open Filter OAI.Erdos970 Erdos970Dependency.InvariantCostBound CoutRenouvellement687
open NumberTheoryLean.FinitePathGeometry
open scoped Asymptotics

theorem exp_gamma : Real.exp Real.eulerMascheroniConstant < 9/5 := by
  have harm : (harmonic 64 : ℚ) < 4744/1000 := by decide +kernel
  have harm' : ((harmonic 64 : ℚ) : ℝ) < 4744/1000 := calc
    _ < ((4744/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr harm
    _ = _ := by norm_num
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, if_false] at hu
  norm_num only [Nat.cast_ofNat] at hu
  rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have logt := cost_trapezoid (by norm_num : (0:ℝ) < 9)
  norm_num [cost] at logt
  have id : Real.log (9/5) = Real.log 2 - Real.log (10/9) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 9/5)).mp
  rw [id]
  linarith only [hu,harm',logt,Real.log_two_gt_d9]

theorem cost_bound : costMass ≤ 26/5 := by
  have h := cost_upper_sharp
  change costMass ≤ 13*(2*Real.exp Real.eulerMascheroniConstant)/9 at h
  linarith only [h,exp_gamma]

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+99/1000:ℝ)) := by
  have bound := BorneResolvante687.upper (d := 99/2000) (u := 341/2600)
    (by norm_num) (by norm_num) cost_bound (by norm_num) (by norm_num) (by norm_num)
  convert bound using 1 <;> norm_num

end BorneCout687
#print axioms BorneCout687.upper
