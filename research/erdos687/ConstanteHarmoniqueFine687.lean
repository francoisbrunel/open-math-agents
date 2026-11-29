import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace ConstanteHarmoniqueFine687

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
private theorem partialSum : harmonic 4096 < 8895104/1000000 := by decide +kernel

theorem exp_bound : Real.exp Real.eulerMascheroniConstant < 17813/10000 := by
  have upper := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 4096
  simp only [Real.eulerMascheroniSeq',OfNat.ofNat_ne_zero,ite_false] at upper
  norm_num only [Nat.cast_ofNat] at upper
  rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow] at upper
  norm_num only [Nat.cast_ofNat] at upper
  have sum : ((harmonic 4096:ℚ):ℝ) < 8895104/1000000 := calc
    _ < ((8895104/1000000:ℚ):ℝ) := Rat.cast_lt.mpr partialSum
    _ = _ := by norm_num
  have small : Real.eulerMascheroniConstant ≤ 57734/100000 := by
    linarith only [upper,sum,Real.log_two_gt_d9]
  apply (Real.exp_le_exp.mpr small).trans_lt
  have h := Real.exp_bound' (x:=(57734/100000:ℝ)) (n:=12) (by norm_num) (by norm_num) (by norm_num)
  exact h.trans_lt (by norm_num [Finset.sum_range_succ,Nat.factorial])

end ConstanteHarmoniqueFine687
#print axioms ConstanteHarmoniqueFine687.exp_bound
