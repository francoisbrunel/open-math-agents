import BorneCoutNatif687

namespace ConstanteEuler687
open OAI.Erdos970
open NumberTheoryLean.FinitePathGeometry CoutRenouvellement687

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem harmonic_bound : harmonic 2048 < 8202079/1000000 := by decide +kernel

theorem exp_bound : Real.exp Real.eulerMascheroniConstant < 891/500 := by
  have hr : ((harmonic 2048 : ℚ) : ℝ) < 8202079/1000000 := calc
    _ < ((8202079/1000000 : ℚ) : ℝ) := Rat.cast_lt.mpr harmonic_bound
    _ = _ := by norm_num
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  simp only [Real.eulerMascheroniSeq',OfNat.ofNat_ne_zero,if_false] at hu
  norm_num only [Nat.cast_ofNat] at hu
  rw [show (2048:ℝ) = 2^11 by norm_num,Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have h := cost_trapezoid (by norm_num : (0:ℝ) < 891/109)
  norm_num [cost] at h
  have id : Real.log (891/500) = Real.log 2 - Real.log (1000/891) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 891/500)).mp
  rw [id]
  linarith only [hu,hr,h,Real.log_two_gt_d9]

end ConstanteEuler687

#print axioms ConstanteEuler687.exp_bound
