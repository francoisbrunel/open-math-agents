import CribleFin687
import CribleTransfert687

/-! A tunable upper-sieve constant for progressions at logarithmic cutoffs. -/
namespace ProgressionFine687
open Filter Transfert687 GainVariable687 Progressions687 CribleTransfert687
open scoped Asymptotics
open OAI.Erdos970.NumberTheoryLean

private theorem length_lower {x : ℕ} {d θ : ℝ} (ht : θ < 1) (hd : 0 < d) (hh : d ≤ 1/2)
    (hx : 1 ≤ x) (hL : 4 ≤ Real.log (x:ℝ))
    (hpow : 2*(Real.log (x:ℝ))^4 ≤ (x:ℝ)^θ) (hlz : 0 < Real.log (top d x)) :
    (x:ℝ)*(x:ℝ)^(1-θ) ≤ (length d x : ℝ) := by
  let L := Real.log (x:ℝ)
  have hL' : 4 ≤ L := hL
  have hpos : 0 < L := by linarith
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx
  have hM : 1 ≤ (x:ℝ)^(1-θ) := by
    exact Real.one_le_rpow (by exact_mod_cast hx) (sub_pos.mpr ht).le
  have hden : L^d ≤ L := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) (show d ≤ 1 by linarith))
  have hlow : (x:ℝ)/L ≤ top d x :=
    div_le_div_of_nonneg_left hxpos.le (Real.rpow_pos_of_pos hpos _) hden
  have htop : top d x ≤ x := div_le_self hxpos.le (Real.one_le_rpow (by linarith) hd.le)
  have hlog := Real.log_le_log (div_pos hxpos (Real.rpow_pos_of_pos hpos d)) htop
  change Real.log (top d x) ≤ L at hlog
  have big : 2*(x:ℝ)*(x:ℝ)^(1-θ) ≤ ((x:ℝ)/L)^2 / L^2 := by
    have hp := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (x:ℝ)*(x:ℝ)^(1-θ) by positivity)
    have hs : (x:ℝ)^(1-θ)*(x:ℝ)^θ = x := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    have hprod : 2*(x:ℝ)*(x:ℝ)^(1-θ)*L^4 ≤ (x:ℝ)^2 := by
      calc
        _ = ((x:ℝ)*(x:ℝ)^(1-θ))*(2*L^4) := by ring
        _ ≤ ((x:ℝ)*(x:ℝ)^(1-θ))*(x:ℝ)^θ := hp
        _ = (x:ℝ) * ((x:ℝ)^(1-θ)*(x:ℝ)^θ) := by ring
        _ = (x:ℝ)^2 := by rw [hs]; ring
    calc
      _ ≤ (x:ℝ)^2/L^4 := (le_div_iff₀ (by positivity)).2 hprod
      _ = _ := by field_simp
  have cmp : ((x:ℝ)/L)^2/L^2 ≤ (top d x)^2/(Real.log (top d x))^2 := by gcongr
  have floorlt := Nat.lt_floor_add_one ((top d x)^2/(Real.log (top d x))^2)
  change _ < (length d x : ℝ)+1 at floorlt
  have h1 : (1:ℝ) ≤ (x:ℝ)*(x:ℝ)^(1-θ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hx) hM
  linarith [big.trans cmp]

/-- A class modulo q can be estimated using any smaller reference modulus p
    between the real cutoff and x. This includes primes q above x. -/
theorem progression_at_reference_with {d θ η : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (he : 0 < η) (hd : 0 < d) (hh : d ≤ 1/2) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (p q : ℕ), p ≤ x → top d x ≤ (p:ℝ) →
      p ≤ q → q.Prime → ⌊top d x⌋₊ < q →
      (charge (survivors ⌊top d x⌋₊ (length d x) a) a q : ℝ) ≤ ((2+η)*(1+θ)/(1-θ))*(classUnit d x/p) := by
  have hinf : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inf := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  have slow := ((isLittleO_log_rpow_rpow_atTop 4 ht).comp_tendsto inf).bound
    (by norm_num : 0 < (1/2:ℝ))
  obtain ⟨Jmin,hfilter⟩ := eventually_atTop.mp (CribleFin687.asymptotic_interval η he)
  have grow := (tendsto_rpow_atTop (sub_pos.mpr ht1)).comp inf
  filter_upwards [hinf.eventually_ge_atTop 4, eventually_ge_atTop (1:ℕ),slow,
    grow.eventually_ge_atTop (max (Jmin:ℝ) (1/θ))] with x hL hx hslow huge
  let L := Real.log (x:ℝ)
  let z := top d x
  let N := length d x
  have hL' : 4 ≤ L := hL
  have hl : 0 < L := by linarith
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx
  change max (Jmin:ℝ) (1/θ) ≤ (x:ℝ)^(1-θ) at huge
  change ‖L^(4:ℝ)‖ ≤ (1/2:ℝ)*‖(x:ℝ)^θ‖ at hslow
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hslow
  norm_num only [Real.rpow_ofNat] at hslow
  have hpow : 2*L^4 ≤ (x:ℝ)^θ := by linarith
  have hpden := Real.rpow_pos_of_pos hl d
  have hlog : Real.log z = L-d*Real.log L := by
    change Real.log ((x:ℝ)/L^d) = _
    rw [Real.log_div hxpos.ne' hpden.ne', Real.log_rpow hl]
  have hlower : L/2 ≤ Real.log z := by
    rw [hlog]
    linarith [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (show 1 ≤ L by linarith)),
      Real.log_le_sub_one_of_pos hl]
  have hzlog : 2 ≤ Real.log z := by linarith
  have hzpos : 0 < z := div_pos hxpos hpden
  have hz : 2 ≤ z := by linarith [Real.log_le_sub_one_of_pos hzpos]
  have hN : (x:ℝ)*(x:ℝ)^(1-θ) ≤ (N:ℝ) := length_lower ht1 hd hh hx hL hpow (by linarith)
  have hNup : (N:ℝ) ≤ z^2 / (Real.log z)^2 := Nat.floor_le (by positivity)
  intro a p q px hzpr hpq prime hzp
  change z ≤ (p:ℝ) at hzpr
  have hpr := hzpos.trans_le hzpr
  have ppos : 0 < p := by exact_mod_cast hpr
  let M := (N:ℝ)/p
  let J := N/p+1
  have hMJ : M ≤ (J:ℝ) := (div_le_iff₀ hpr).2 (by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul ppos).1 (Nat.lt_succ_self (N/p))).le)
  have hJM : (J:ℝ) ≤ M+1 := by
    dsimp [J,M]; push_cast
    exact add_le_add Nat.cast_div_le (le_refl (1:ℝ))
  have hMlow : (x:ℝ)^(1-θ) ≤ M := (le_div_iff₀ hpr).2 <| calc
    _ ≤ (x:ℝ)^(1-θ)*(x:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast px) (by positivity)
    _ = _ := mul_comm _ _
    _ ≤ _ := hN
  have hMup : M ≤ z/2 := (div_le_iff₀ hpr).2 <| calc
    (N:ℝ) ≤ z^2/(Real.log z)^2 := hNup
    _ ≤ z^2/(2:ℝ)^2 := by gcongr
    _ ≤ (z/2)*p := by nlinarith [mul_le_mul_of_nonneg_left hzpr hzpos.le, sq_nonneg z]
  have hJz : J ≤ ⌊z⌋₊ := (Nat.le_floor_iff hzpos.le).2 (by linarith)
  have hlogJ : (1-θ)*L ≤ Real.log (J:ℝ) := by
    simpa only [Real.log_rpow hxpos] using Real.log_le_log (Real.rpow_pos_of_pos hxpos (1-θ)) (hMlow.trans hMJ)
  have hmin : Jmin ≤ J := by exact_mod_cast ((le_max_left _ _).trans (huge.trans (hMlow.trans hMJ)))
  have hlarge : 1/θ ≤ M := (le_max_right _ _).trans (huge.trans hMlow)
  have hround : 1 ≤ M*θ := (div_le_iff₀ ht).mp hlarge
  have rounded : (J:ℝ) ≤ (1+θ)*M := by nlinarith only [hJM,hround]
  have hquot : (J:ℝ)/Real.log J ≤ ((1+θ)/(1-θ))*(M/L) := calc
    _ ≤ ((1+θ)*M)/((1-θ)*L) :=
      div_le_div₀ (by positivity) rounded (mul_pos (sub_pos.mpr ht1) hl) hlogJ
    _ = _ := by ring
  obtain ⟨b,hb⟩ := charge_le_index_sieve (N := N) prime hzp a
  have incl : siftedIndices ⌊z⌋₊ (N/q+1) b ⊆ siftedIndices ⌊z⌋₊ J b := by
    intro i hi
    obtain ⟨hI,avoid⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hI).trans_le (Nat.add_le_add_right (Nat.div_le_div_left hpq ppos) 1)),avoid⟩
  have embedded := hb.trans (Finset.card_le_card incl)
  rw [index_eq_cutoff] at embedded
  have found := hfilter J hmin ⌊z⌋₊ hJz b
  calc
    _ ≤ ((LargePrimeDeletion.cutoffSurvivors J ⌊z⌋₊ b).card:ℝ) := by exact_mod_cast embedded
    _ ≤ (2+η)*((J:ℝ)/Real.log J) := found
    _ ≤ (2+η)*(((1+θ)/(1-θ))*(M/L)) :=
      mul_le_mul_of_nonneg_left hquot (by linarith)
    _ = _ := by unfold classUnit; dsimp [M,N,L]; ring

theorem progression_at_reference {d : ℝ} (hd : 0 < d) (hh : d ≤ 1/2) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (p q : ℕ), p ≤ x → top d x ≤ (p:ℝ) →
      p ≤ q → q.Prime → ⌊top d x⌋₊ < q →
      (charge (survivors ⌊top d x⌋₊ (length d x) a) a q : ℝ) ≤ (9/4)*(classUnit d x/p) := by
  have eq : (2+(1/8:ℝ))*(1+1/35)/(1-1/35)=9/4 := by norm_num
  simpa only [eq] using progression_at_reference_with (θ := 1/35) (η := 1/8)
    (by norm_num) (by norm_num) (by norm_num) hd hh

theorem uniform_progression_with {d θ η : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (he : 0 < η) (hd : 0 < d) (hh : d ≤ 1/2) :
    progressionBound ((2+η)*(1+θ)/(1-θ)) d := by
  filter_upwards [progression_at_reference_with ht ht1 he hd hh] with x estimate
  intro a p hp
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hin
  have large : ⌊top d x⌋₊ < p := lt_of_not_ge fun h => hout (Nat.mem_primesLE.mpr ⟨h,prime⟩)
  have ref : top d x ≤ (p:ℝ) := (Nat.lt_floor_add_one _).le.trans
    (by exact_mod_cast (show ⌊top d x⌋₊+1 ≤ p by omega))
  exact estimate a p p le ref le_rfl prime large

theorem uniform_progression {d : ℝ} (hd : 0 < d) (hh : d ≤ 1/2) :
    progressionBound (9/4) d := by
  have eq : (2+(1/8:ℝ))*(1+1/35)/(1-1/35)=9/4 := by norm_num
  simpa only [eq] using uniform_progression_with (θ := 1/35) (η := 1/8)
    (by norm_num) (by norm_num) (by norm_num) hd hh

end ProgressionFine687

#print axioms ProgressionFine687.uniform_progression
#print axioms ProgressionFine687.uniform_progression_with
