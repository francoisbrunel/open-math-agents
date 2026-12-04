import GainRayon687

namespace GainDemi687
open Filter

private theorem prime_cap (n : ℕ) : n.primesLE.card ≤ n := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 n))

/-- Every fixed coefficient below one half holds uniformly over both
prime cutoffs once the number of newly available primes is large. -/
theorem uniform {c : ℝ} (cp : 0 < c) (ch : c < 1/2) :
    ∀ᶠ r : ℕ in atTop, ∀ z x : ℕ, z ≤ x → r ≤ (x.primesLE \ z.primesLE).card →
      Erdos687.Y z + ⌊c*r*Real.log r⌋₊ ≤ Erdos687.Y x := by
  obtain ⟨t,ct,th⟩ := exists_between ch
  have tp := cp.trans ct
  let e := 1-c/t
  have ep : 0 < e := sub_pos.mpr ((div_lt_one tp).2 ct)
  have gap : 0 < 1-2*t := by linarith
  have inf := (tendsto_natCast_atTop_atTop : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop)
  have slow := (isLittleO_log_rpow_rpow_atTop 2 gap).comp_tendsto inf
  filter_upwards [slow.bound (show 0 < e/5 by positivity),
    (Real.tendsto_log_atTop.comp inf).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with r small logs hr
  intro z x zx fresh
  let L := Real.log (r:ℝ)
  let F := (r:ℝ)^t
  let R := ⌊F⌋₊
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  have L1 : 1 ≤ L := logs
  have lp : 0 < L := by linarith
  have f1 : 1 ≤ F := Real.one_le_rpow one tp.le
  have fp : 0 < F := by linarith
  have r1 : 1 ≤ R := (Nat.le_floor_iff fp.le).2 (by simpa using f1)
  have fr : (R:ℝ) ≤ F := Nat.floor_le fp.le
  have rr : R ≤ r := by
    exact_mod_cast fr.trans (calc F ≤ (r:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
                                  _ = _ := Real.rpow_one _)
  have rx : r ≤ x := fresh.trans ((Finset.card_le_card Finset.sdiff_subset).trans (prime_cap x))
  apply GainRayon687.gain_any_radius zx r1 (rr.trans rx)
  have charge : ((max z R).primesLE \ z.primesLE).card ≤ R := by
    rcases le_total R z with hz|hz
    · simp [max_eq_left hz]
    · rw [max_eq_right hz]
      exact (Finset.card_le_card Finset.sdiff_subset).trans (prime_cap R)
  have lb : t*L ≤ Real.log ((R:ℝ)+1) := by
    have h := Real.log_le_log fp (Nat.lt_floor_add_one F).le
    simpa [R,F,Real.log_rpow rp,L] using h
  have Jle := Nat.floor_le (show 0 ≤ c*(r:ℝ)*Real.log r from mul_nonneg (mul_nonneg cp.le rp.le) lp.le)
  have main : (⌊c*r*Real.log r⌋₊:ℝ)/Real.log ((R:ℝ)+1) ≤ (c/t)*r := calc
    _ ≤ (c*(r:ℝ)*L)/(t*L) := div_le_div₀ (by positivity) Jle (mul_pos tp lp) lb
    _ = _ := by field_simp
  have harm : (harmonic R:ℝ) ≤ 2*L := by
    have hi := harmonic_le_one_add_log R
    change _ ≤ 1+Real.log (R:ℝ) at hi
    have u := Real.log_le_log (by exact_mod_cast r1 : 0 < (R:ℝ)) (by exact_mod_cast rr : (R:ℝ) ≤ r)
    change Real.log (R:ℝ) ≤ L at u
    linarith
  have hn : 0 ≤ (harmonic R:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact Finset.sum_nonneg fun d _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity
  have sq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg R) hn)
    (mul_le_mul fr harm hn fp.le) 2
  change ‖Real.log (r:ℝ)^(2:ℝ)‖ ≤ (e/5)*‖(r:ℝ)^(1-2*t)‖ at small
  rw [Real.norm_of_nonneg (Real.rpow_nonneg lp.le _),Real.norm_of_nonneg (Real.rpow_nonneg rp.le _)] at small
  norm_num only [Real.rpow_ofNat] at small
  change L^2 ≤ e/5*(r:ℝ)^(1-2*t) at small
  have identity : F^2*(r:ℝ)^(1-2*t) = r := by
    dsimp [F]
    rw [← Real.rpow_mul_natCast rp.le,← Real.rpow_add rp]
    norm_num [show t*(2:ℝ)+(1-2*t)=1 by ring]
  have error : 5*(F^2*L^2) ≤ e*r := calc
    _ ≤ 5*(F^2*(e/5*(r:ℝ)^(1-2*t))) := by gcongr
    _ = e*(F^2*(r:ℝ)^(1-2*t)) := by ring
    _ = e*r := by rw [identity]
  have fsmall : F ≤ F^2*L^2 := by
    have h := mul_le_mul f1 L1 (by norm_num) fp.le
    nlinarith [sq_nonneg (F*L-1),mul_nonneg (sub_nonneg.mpr L1) fp.le]
  have realCharge : ((((max z R).primesLE \ z.primesLE).card):ℝ) ≤ R := by exact_mod_cast charge
  have ef : (c/t)*(r:ℝ)+e*r=r := by dsimp [e]; ring
  have target : (r:ℝ) ≤ (x.primesLE \ z.primesLE).card := by exact_mod_cast fresh
  linarith only [main,sq,realCharge,fr,fsmall,error,ef,target,
    show (F*(2*L))^2 = 4*(F^2*L^2) by ring]

end GainDemi687
#print axioms GainDemi687.uniform
