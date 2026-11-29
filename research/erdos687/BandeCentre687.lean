import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace BandeCentre687
open Finset

theorem reserve {x : ℕ} (hx : 256≤x)
    (small : (Nat.primeCounting x:ℝ) ≤ 8*x/Real.log x) :
    (x:ℝ)/Real.log x < (((128*x).primesLE\x.primesLE).card:ℝ) := by
  have xr : (256:ℝ)≤x := by exact_mod_cast hx
  have xp : (0:ℝ)<x := by linarith
  have lp := Real.log_pos (show (1:ℝ)<x by linarith)
  have logtwo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have plus : 128*(x:ℝ)+1 ≤ (x:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right xr xp.le]
  have denom : 0<Real.log (128*(x:ℝ)) := Real.log_pos (by linarith)
  have logbig := Real.log_le_log (by positivity : 0<128*(x:ℝ)+1) plus
  rw [Real.log_pow] at logbig
  norm_num only [Nat.cast_ofNat] at logbig
  have divisor : Real.log (128*(x:ℝ)) ≤ 2*Real.log x :=
    (Real.log_le_log (by positivity) (show 128*(x:ℝ) ≤ 128*x+1 by linarith)).trans (by simpa using logbig)
  have num : 32*(x:ℝ) ≤ 128*x*Real.log 2 - Real.log (128*x+1) := by
    nlinarith [Real.log_le_sub_one_of_pos xp,mul_le_mul_of_nonneg_right logtwo xp.le]
  have lower := Chebyshev.pi_ge (128*x)
  push_cast at lower
  have hi : 16*(x:ℝ)/Real.log x ≤ Nat.primeCounting (128*x) := calc
    _ = 32*(x:ℝ)/(2*Real.log x) := by ring
    _ ≤ (128*(x:ℝ)*Real.log 2 - Real.log (128*x+1))/Real.log (128*x) :=
      div_le_div₀ (by linarith) num denom divisor
    _ ≤ _ := lower
  have sub : x.primesLE ⊆ (128*x).primesLE := by
    intro p hp
    obtain ⟨cap,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  simp only [Nat.primesLE_card_eq_primeCounting]
  have gap : (x:ℝ)/Real.log x < 16*x/Real.log x-8*x/Real.log x := by
    rw [← sub_div]; apply (div_lt_div_iff_of_pos_right lp).mpr; linarith
  linarith

end BandeCentre687
#print axioms BandeCentre687.reserve
