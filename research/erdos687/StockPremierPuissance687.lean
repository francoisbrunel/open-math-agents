import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import PrimeNumberTheoremAnd.Erdos970.Consequences

namespace StockPremierPuissance687
open Filter Finset

private theorem prime_count :
    ∀ᶠ n : ℕ in atTop, (99/100:ℝ)*((n:ℝ)/Real.log n) ≤ Nat.primeCounting n := by
  have err := _root_.Erdos970.pi_alt'.isLittleO.bound (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually err,eventually_ge_atTop (2:ℕ)] with n h hn
  change ‖(Nat.primeCounting ⌊(n:ℝ)⌋₊:ℝ) - (n:ℝ)/Real.log n‖ ≤
    1/100*‖(n:ℝ)/Real.log n‖ at h
  have lp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [Nat.floor_natCast,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) lp.le)] at h
  linarith only [(abs_le.mp h).1]

theorem stock :
    ∀ᶠ k : ℕ in atTop, (48/1000:ℝ)*(k:ℝ)^20/Real.log k <
      (((k^20).primesLE \ (k^10).primesLE).card:ℝ) := by
  have growth : Tendsto (fun k : ℕ => k^20) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max b 1)] with k hk
    have kp : 0 < k := (le_max_right _ _).trans hk
    have power := Nat.pow_le_pow_right kp (by decide : 1 ≤ 20)
    exact ((le_max_left _ _).trans hk).trans (by simpa using power)
  filter_upwards [growth.eventually prime_count,eventually_ge_atTop (1000:ℕ)] with k h hk
  have kbig : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have lp : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
  have pos : (0:ℝ) < k := by linarith
  have er : 1000*Real.log (k:ℝ) ≤ (k:ℝ)^10 := calc
    _ ≤ 1000*(k:ℝ) := by linarith [Real.log_le_sub_one_of_pos pos]
    _ ≤ (k:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr kbig) pos.le]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have tiny : (k:ℝ)^10 ≤ (1/1000)*(k:ℝ)^20/Real.log k := by
    apply (le_div_iff₀ lp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left er (show (0:ℝ)≤(k:ℝ)^10 by positivity)]
  have sub : (k^10).primesLE ⊆ (k^20).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
      (Nat.pow_le_pow_right (by omega : 0<k) (by decide)),(Nat.mem_primesLE.mp hp).2⟩
  have small : (k^10).primesLE ⊆ Icc 1 (k^10) := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  have cr := card_le_card small
  rw [Nat.card_Icc] at cr
  have cr' : (((k^10).primesLE).card:ℝ) ≤ (k:ℝ)^10 := by
    exact_mod_cast (show ((k^10).primesLE).card ≤ k^10 by omega)
  have count := card_sdiff_add_card_eq_card sub
  have creal := congrArg (fun x : ℕ => (x:ℝ)) count
  push_cast at creal
  rw [Nat.primesLE_card_eq_primeCounting (k^20)] at creal
  change (99/100:ℝ)*(((k^20:ℕ):ℝ)/Real.log ((k^20:ℕ):ℝ)) ≤ _ at h
  rw [Nat.cast_pow,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have size : 0 < (k:ℝ)^20/Real.log k := by positivity
  have h' : (99/2000:ℝ)*((k:ℝ)^20/Real.log k) ≤ Nat.primeCounting (k^20) := by
    convert h using 1 <;> ring
  rw [mul_div_assoc] at tiny ⊢
  linarith only [h',creal,tiny,cr',size]

end StockPremierPuissance687

#print axioms StockPremierPuissance687.stock
