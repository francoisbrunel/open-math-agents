import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference

namespace OAI.Erdos970.ErdosOmissionTail
open Set MeasureTheory ErdosContinuousOmission

theorem window_discount (k : ℕ) (r : ℝ)
    (rp : 0 ≤ r) (room : ((k:ℝ)+3)^2+1/3 ≤ r*((k:ℝ)+4)^2) {S a b c : ℝ}
    (hSlo : (k:ℝ) ≤ S) (hShi : S ≤ 2*(k:ℝ)) (hSc : (k:ℝ)*c ≤ S)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hba : b ≤ a)
    (hc1 : 1 ≤ c) (hcb : c ≤ b) :
    lastWindowCoefficient S a b c ≤
      (r*(((k:ℝ)+4)^2/2))*(3*(S+a+b+c)/((k:ℝ)+3)-2) := by
  let m : ℝ := (k:ℝ)+3
  let T : ℝ := S+a+b+c
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hm : 0 < m := by dsimp [m]; linarith
  have hTlo : m ≤ T := by dsimp [m,T]; linarith
  have hThi : T ≤ 2*m := by dsimp [m,T]; linarith
  have hTc : m*c ≤ T := by dsimp [m,T]; nlinarith
  have hmean1 : 1 ≤ T/m := (one_le_div hm).mpr hTlo
  have hmean2 : T/m ≤ 2 := (div_le_iff₀ hm).mpr hThi
  have hmean : (T/m)^2 ≤ 3*(T/m)-2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hmean1) (sub_nonneg.mpr hmean2)
    nlinarith
  have cl : 0 ≤ T-c := by dsimp [T]; linarith
  have cube := pow_le_pow_left₀ cl (show T-c ≤ S+2*a by dsimp [T]; linarith) 3
  have upper : lastWindowCoefficient S a b c ≤ T^2/2+c^2/6 := by
    unfold lastWindowCoefficient
    apply (div_le_iff₀ (by linarith : 0 < 12*c)).mpr
    change (S+a+b+2*c)^3-(S+2*a)^3 ≤ _
    dsimp [T] at cube ⊢
    linarith only [cube]
  have cm : c ≤ T/m := (le_div_iff₀ hm).mpr (by linarith only [hTc])
  have cs := pow_le_pow_left₀ (show 0 ≤ c by linarith) cm 2
  have cancel : m*(T/m)=T := by field_simp [hm.ne']
  have sq : T^2=m^2*(T/m)^2 := by rw [← mul_pow,cancel]
  have cap : m^2+1/3 ≤ r*((k:ℝ)+4)^2 := room
  have avg := mul_le_mul_of_nonneg_right cap (sq_nonneg (T/m))
  have lin := mul_le_mul_of_nonneg_left hmean (mul_nonneg rp (sq_nonneg ((k:ℝ)+4)))
  change lastWindowCoefficient S a b c ≤ r*(((k:ℝ)+4)^2/2)*(3*T/m-2)
  rw [sq] at upper
  calc
    _ ≤ m^2*(T/m)^2/2 + c^2/6 := upper
    _ ≤ m^2*(T/m)^2/2 + (T/m)^2/6 :=
      add_le_add (le_refl _) (div_le_div_of_nonneg_right cs (by norm_num : (0:ℝ) ≤ 6))
    _ = ((m^2+1/3)*(T/m)^2)/2 := by ring
    _ ≤ (r*((k:ℝ)+4)^2*(T/m)^2)/2 := div_le_div_of_nonneg_right avg (by norm_num)
    _ ≤ (r*((k:ℝ)+4)^2*(3*(T/m)-2))/2 := div_le_div_of_nonneg_right lin (by norm_num)
    _ = _ := by ring

theorem terminal_discount (k : ℕ) (r : ℝ)
    (rp : 0 ≤ r) (room : ((k:ℝ)+3)^2+1/3 ≤ r*((k:ℝ)+4)^2) {S b : ℝ}
    (hSlo : (k:ℝ) ≤ S) (hShi : S ≤ 2*(k:ℝ)) (hSb : (k:ℝ)*b ≤ S)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b ≤ (r*(((k:ℝ)+4)^2/2))*orderedAffine ((k:ℝ)+3) 3 S b := by
  let m : ℝ := (k:ℝ)+3
  let C : ℝ := r*(((k:ℝ)+4)^2/2)
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hS : 0 ≤ S := hk.trans hSlo
  have hmiddle : ∀ a ∈ Icc (1:ℝ) b,∀ u ∈ Icc (1:ℝ) a,
      windowMiddle S a u ≤ C/(a*u)*orderedAffine m 1 (S+a+u) u := by
    intro a ha u hu
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hu2 : u ≤ 2 := hu.2.trans ha2
    have ha0 : 0 < a := by linarith [ha.1]
    have hu0 : 0 < u := by linarith [hu.1]
    have hpmap : Continuous (fun c : ℝ => ((a,u),c)) := by fun_prop
    have hlower : Continuous (windowKernel S a u) := by
      simpa only [Function.comp_def] using! (windowKernel_continuous S).comp hpmap
    have hupper := (orderedAffine_shift_div_continuous m 0 (S+a+u)).const_mul (C/(a*u))
    have hh := intervalIntegral.integral_mono_on hu.1
      (hlower.intervalIntegrable (μ := volume) 1 u) (hupper.intervalIntegrable (μ := volume) 1 u) (fun c hc => by
        have hc0 : 0 < c := by linarith [hc.1]
        have hcb : c ≤ b := hc.2.trans (hu.2.trans ha.2)
        have hSc : (k:ℝ)*c ≤ S := (mul_le_mul_of_nonneg_left hcb hk).trans hSb
        have hw := window_discount k r rp room hSlo hShi hSc ha.1 ha2 hu.1 hu.2 hc.1 hc.2
        rw [windowKernel_literal ha.1 hu.1 hc.1]
        change lastWindowCoefficient S a u c/(a*u*c) ≤ C/(a*u)*(orderedAffine m 0 (S+a+u+c) c/(max 1 c))
        rw [orderedAffine_zero,max_eq_right hc.1]
        have hd := div_le_div_of_nonneg_right hw (show 0 ≤ a*u*c by positivity)
        convert! hd using 1; dsimp [C,m]; ring)
    unfold windowMiddle
    rw [baseCutoff_on hu.1 hu2]
    apply hh.trans_eq
    rw [intervalIntegral.integral_const_mul,orderedAffine_succ m 0 (S+a+u) u,baseCutoff_on hu.1 hu2]
  have houter : ∀ a ∈ Icc (1:ℝ) b,windowOuter S a ≤ C/a*orderedAffine m 2 (S+a) a := by
    intro a ha
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hpmap : Continuous (fun u : ℝ => (a,u)) := by fun_prop
    have hlower : Continuous (windowMiddle S a) := by
      simpa only [Function.comp_def] using! (windowMiddle_continuous S).comp hpmap
    have hupper := (orderedAffine_shift_div_continuous m 1 (S+a)).const_mul (C/a)
    have hh := intervalIntegral.integral_mono_on ha.1
      (hlower.intervalIntegrable (μ := volume) 1 a) (hupper.intervalIntegrable (μ := volume) 1 a) (fun u hu => by
        have hw := hmiddle a ha u hu
        change windowMiddle S a u ≤ C/a*(orderedAffine m 1 (S+a+u) u/(max 1 u))
        rw [max_eq_right hu.1]
        convert! hw using 1; ring)
    unfold windowOuter
    rw [baseCutoff_on ha.1 ha2]
    apply hh.trans_eq
    rw [intervalIntegral.integral_const_mul,orderedAffine_succ m 1 (S+a) a,baseCutoff_on ha.1 ha2]
  rw [scalarTailMass_zero_eq_windowMass hS hb1 hb2,windowMass,baseCutoff_on hb1 hb2]
  have hupper := (orderedAffine_shift_div_continuous m 2 S).const_mul C
  have hh := intervalIntegral.integral_mono_on hb1
    ((windowOuter_continuous S).intervalIntegrable (μ := volume) 1 b)
    (hupper.intervalIntegrable (μ := volume) 1 b) (fun a ha => by
      have hw := houter a ha
      change windowOuter S a ≤ C*(orderedAffine m 2 (S+a) a/(max 1 a))
      rw [max_eq_right ha.1]
      convert! hw using 1; ring)
  apply hh.trans_eq
  rw [intervalIntegral.integral_const_mul,orderedAffine_succ m 2 S b,baseCutoff_on hb1 hb2]

theorem scalar_discount (n k : ℕ) (r : ℝ)
    (rp : 0 ≤ r) (room : ((k:ℝ)+(n:ℝ)+3)^2+1/3 ≤ r*((k:ℝ)+(n:ℝ)+4)^2) {S b : ℝ}
    (hSlo : (k:ℝ) ≤ S) (hShi : S ≤ 2*(k:ℝ)) (hSb : (k:ℝ)*b ≤ S)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass n S b ≤ (r*(((k:ℝ)+(n:ℝ)+4)^2/2))*
      orderedAffine ((k:ℝ)+(n:ℝ)+3) (n+3) S b := by
  induction n generalizing k S b with
  | zero =>
    simpa only [Nat.cast_zero,add_zero,Nat.zero_add] using terminal_discount k r rp (by simpa using room) hSlo hShi hSb hb1 hb2
  | succ n ih =>
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hS : 0 ≤ S := hk.trans hSlo
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+((n:ℝ)+1)+4=(k:ℝ)+(n:ℝ)+5 by ring,
      show (k:ℝ)+((n:ℝ)+1)+3=(k:ℝ)+(n:ℝ)+4 by ring,
      show (n+1)+3=(n+3)+1 by omega]
    let m : ℝ := (k:ℝ)+(n:ℝ)+4
    let C : ℝ := r*(((k:ℝ)+(n:ℝ)+5)^2/2)
    change scalarTailMass (n+1) S b ≤ C*orderedAffine m ((n+3)+1) S b
    rw [scalarTailMass_succ n hS hb1 hb2,orderedAffine_succ,baseCutoff_on hb1 hb2,
      ← intervalIntegral.integral_const_mul]
    have hpmap : Continuous (fun x : ℝ => (S+x,x)) := by fun_prop
    have hc : Continuous (fun x : ℝ => scalarTailMass n (S+x) x/(max 1 x)) :=
      ((scalarTailMass_continuous n).comp hpmap).div (continuous_const.max continuous_id)
        (fun x => ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)))
    have hlow : IntervalIntegrable (fun x : ℝ => scalarTailMass n (S+x) x/x) volume 1 b := by
      apply (hc.intervalIntegrable (μ := volume) 1 b).congr_uIoo
      intro x hx
      rw [uIoo_of_le hb1] at hx
      simp only [max_eq_right hx.1.le]
    have hupper := (orderedAffine_shift_div_continuous m (n+3) S).const_mul C
    apply intervalIntegral.integral_mono_on hb1 hlow (hupper.intervalIntegrable (μ := volume) 1 b)
    intro x hx
    have hx2 : x ≤ 2 := hx.2.trans hb2
    have hlo : ((k+1:ℕ):ℝ) ≤ S+x := by push_cast; linarith [hx.1]
    have hhi : S+x ≤ 2*((k+1:ℕ):ℝ) := by push_cast; linarith
    have horder : ((k+1:ℕ):ℝ)*x ≤ S+x := by
      have hh := mul_le_mul_of_nonneg_left hx.2 hk
      push_cast
      nlinarith
    have room' : (((k+1:ℕ):ℝ)+(n:ℝ)+3)^2+1/3 ≤ r*(((k+1:ℕ):ℝ)+(n:ℝ)+4)^2 := by
      push_cast at room ⊢
      linarith only [room]
    have hh := ih (k+1) room' hlo hhi horder hx.1 hx2
    have hm : ((k+1:ℕ):ℝ)+(n:ℝ)+3=m := by dsimp [m]; push_cast; ring
    have hC : r*((((k+1:ℕ):ℝ)+(n:ℝ)+4)^2/2)=C := by dsimp [C]; push_cast; ring
    rw [hm,hC] at hh
    rw [max_eq_right hx.1]
    have hd := div_le_div_of_nonneg_right hh (show 0 ≤ x by linarith [hx.1])
    convert! hd using 1; ring

theorem factorial_discount (n : ℕ) (r : ℝ)
    (rp : 0 ≤ r) (room : ((n:ℝ)+4)^2+1/3 ≤ r*((n:ℝ)+5)^2) :
    omissionLossTerm (n+3) ≤
      (r*((1:ℝ)/2*(3/Real.log 2-2)))*weightedExpTerm (Real.log 2) (n+4) := by
  have hh := scalar_discount (n+1) 0 r rp (by push_cast; linarith only [room]) (S := 0) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  norm_num only [Nat.cast_zero,zero_add] at hh
  have hm : ((n+1:ℕ):ℝ)+3=((n+4:ℕ):ℝ) := by push_cast; ring
  rw [hm,show (n+1)+3=n+4 by omega,show n+4=(n+3)+1 by omega,orderedAffine_at_two] at hh
  have hc := (actual_loss_le_scalarTailMass (n+1)).trans hh
  have he : (n+1)+2=n+3 := by omega
  rw [he] at hc
  convert! hc using 1
  unfold weightedExpTerm expTerm
  push_cast
  ring

end OAI.Erdos970.ErdosOmissionTail
#print axioms OAI.Erdos970.ErdosOmissionTail.factorial_discount
