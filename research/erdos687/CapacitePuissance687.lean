import CribleFinNatif687
import TransfertLimiteNatif687

namespace CapacitePuissance687
open Filter Finset Transfert687 Progressions687 CribleTransfert687
open OAI.Erdos970.NumberTheoryLean
open scoped BigOperators

def band (k d : ℕ) := (k^(d+1)).primesLE \ (k^d).primesLE

private theorem harmonic {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hl : 1000 ≤ Real.log (k:ℝ)) :
    (∑ p ∈ band k d, (1:ℝ)/p) ≤ (101/100)/(d:ℝ) := by
  have kp : 0 < k := by omega
  have zbig : 2 ≤ k^d := hk.trans (by simpa using Nat.pow_le_pow_right kp hd)
  have zx : k^d ≤ k^(d+1) := Nat.pow_le_pow_right kp (by omega)
  have h := Harmonique687.band_bound (z := ((k^d:ℕ):ℝ))
    (x := k^(d+1)) (by exact_mod_cast zbig) (by exact_mod_cast zx)
  rw [Nat.floor_natCast] at h
  change Real.log ((k^d:ℕ):ℝ)*(∑ p ∈ band k d, (1:ℝ)/p) ≤
      Real.log ((k^(d+1):ℕ):ℝ) - Real.log ((k^d:ℕ):ℝ)+10 at h
  simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < d by omega) : (0:ℝ)<d)).mpr
  apply le_of_mul_le_mul_right (a := Real.log (k:ℝ)) _ (by linarith)
  nlinarith only [h,hl]

private theorem row_bound {k d p Jmin : ℕ} (hk : 100 ≤ k) (enough : Jmin ≤ k)
    (hd : 10 ≤ d) (du : d ≤ 11) (hp : p ∈ band k d)
    (sieve : ∀ J ≥ Jmin, ∀ z : ℕ, J ≤ z → ∀ b : ℕ → ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J z b).card:ℝ) ≤ (201/100)*(J/Real.log J))
    (a : ℕ → ℕ) :
    (charge (survivors (k^10) (k^20) a) a p:ℝ) ≤
      (204/100)*(k:ℝ)^20/((19-d:ℕ)*Real.log k)*(1/p) := by
  let J := k^20/p+1
  have kp : 0 < k := by omega
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
  obtain ⟨last,pr⟩ := Nat.mem_primesLE.mp hin
  have large : k^10 < p := (Nat.pow_le_pow_right kp hd).trans_lt
    (lt_of_not_ge (fun h => hout (Nat.mem_primesLE.mpr ⟨h,pr⟩)))
  have room : k^(19-d) ≤ k^20/p := (Nat.le_div_iff_mul_le pr.pos).mpr (calc
    k^(19-d)*p ≤ k^(19-d)*k^(d+1) := Nat.mul_le_mul_left _ last
    _ = k^20 := by rw [← pow_add,show 19-d+(d+1)=20 by omega])
  have kroom : k ≤ k^(19-d) := by
    simpa using Nat.pow_le_pow_right kp (show 1 ≤ 19-d by omega)
  have minJ : Jmin ≤ J := by dsimp [J]; omega
  have maxJ : J ≤ k^10 := (Nat.div_lt_iff_lt_mul pr.pos).mpr (calc
    k^20 = k^10*k^10 := by rw [← pow_add]
    _ < k^10*p := Nat.mul_lt_mul_of_pos_left large (by positivity))
  have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
  have castCap := Nat.cast_div_le (α := ℝ) (m := k^20) (n := p)
  rw [Nat.cast_pow] at castCap
  have cap : (J:ℝ) ≤ (101/100)*((k:ℝ)^20/p) := by
    dsimp [J]
    push_cast
    have floor : 100 ≤ k^20/p := hk.trans (kroom.trans room)
    have floor' : (100:ℝ) ≤ ((k^20/p:ℕ):ℝ) := by exact_mod_cast floor
    linarith
  have hlog : (19-d:ℕ)*Real.log k ≤ Real.log J := by
    have e : k^(19-d) ≤ J := by dsimp [J]; omega
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(k:ℝ)^(19-d))
      (show (k:ℝ)^(19-d) ≤ (J:ℝ) by exact_mod_cast e)
    simpa only [Real.log_pow] using hh
  have denom : 0 < ((19-d:ℕ):ℝ)*Real.log k := mul_pos
    (by exact_mod_cast (show 0 < 19-d by omega))
    (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
  obtain ⟨b,hb⟩ := charge_le_index_sieve (N := k^20) pr large a
  rw [index_eq_cutoff] at hb
  calc
    _ ≤ ((LargePrimeDeletion.cutoffSurvivors J (k^10) b).card:ℝ) := by exact_mod_cast hb
    _ ≤ (201/100)*(J/Real.log J) := sieve J minJ _ maxJ b
    _ ≤ (201/100)*(((101/100)*((k:ℝ)^20/p))/((19-d:ℕ)*Real.log k)) := by
      gcongr
    _ ≤ _ := by
      have nonneg : 0 ≤ (k:ℝ)^20/(((19-d:ℕ):ℝ)*Real.log k)*(1/p) :=
        mul_nonneg (div_nonneg (by positivity) denom.le) (by positivity)
      convert mul_le_mul_of_nonneg_right
        (show (201/100:ℝ)*(101/100) ≤ 204/100 by norm_num) nonneg using 1 <;> ring

theorem charge_bound :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ → ℕ,
    (∑ p ∈ (k^12).primesLE \ (k^10).primesLE, (charge (survivors (k^10) (k^20) a) a p:ℝ)) ≤
      (47/1000)*(k:ℝ)^20/Real.log k := by
  obtain ⟨Jmin,Jgood⟩ := eventually_atTop.1 (CribleFin687.asymptotic_interval (1/100) (by norm_num))
  have largeLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)
  filter_upwards [eventually_ge_atTop (max Jmin 100),largeLog.eventually_ge_atTop 1000] with k hk hl
  intro a
  change 1000 ≤ Real.log (k:ℝ) at hl
  have hk' : 100 ≤ k := (le_max_right _ _).trans hk
  have lp : 0 < Real.log (k:ℝ) := by linarith
  let C := fun p => (charge (survivors (k^10) (k^20) a) a p:ℝ)
  have one (d : ℕ) (dl : 10 ≤ d) (du : d ≤ 11) :
      (∑ p ∈ band k d, C p) ≤ ((204/100)*(k:ℝ)^20/((19-d:ℕ)*Real.log k))*((101/100)/(d:ℝ)) := by
    have dp : 0 < ((19-d:ℕ):ℝ) := by exact_mod_cast (show 0 < 19-d by omega)
    calc
      _ ≤ ∑ p ∈ band k d, ((204/100)*(k:ℝ)^20/((19-d:ℕ)*Real.log k))*(1/p) := by
        apply sum_le_sum
        intro p hp
        apply row_bound hk' ((le_max_left _ _).trans hk) dl du hp _ a
        intro J hJ z hz b
        convert Jgood J hJ z hz b using 1 <;> norm_num
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left (harmonic (by omega) (by omega) hl)
        positivity
  have kp : 0 < k := by omega
  have l10 : k^10 ≤ k^11 := Nat.pow_le_pow_right kp (by decide)
  have l11 : k^11 ≤ k^12 := Nat.pow_le_pow_right kp (by decide)
  have split : (k^12).primesLE \ (k^10).primesLE = band k 10 ∪ band k 11 := by
    apply Finset.ext
    intro p
    change p ∈ (k^12).primesLE \ (k^10).primesLE ↔
      p ∈ ((k^11).primesLE \ (k^10).primesLE) ∪ ((k^12).primesLE \ (k^11).primesLE)
    simp only [Finset.mem_sdiff,Finset.mem_union,Nat.mem_primesLE]
    by_cases pr : p.Prime <;> simp [pr] <;> omega
  rw [split]
  change (∑ p ∈ band k 10 ∪ band k 11, C p) ≤ _
  have disj : Disjoint (band k 10) (band k 11) :=
    disjoint_left.mpr (fun p h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1)
  rw [sum_union disj]
  have b := add_le_add (one 10 (by decide) (by decide)) (one 11 (by decide) (by decide))
  apply b.trans
  have positive : 0 ≤ (k:ℝ)^20/Real.log k := by positivity
  have coef : (204/100:ℝ)/9*((101/100)/10)+(204/100)/8*((101/100)/11) ≤ 47/1000 := by norm_num
  convert mul_le_mul_of_nonneg_right coef positive using 1 <;>
    norm_num <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

end CapacitePuissance687

#print axioms CapacitePuissance687.charge_bound
