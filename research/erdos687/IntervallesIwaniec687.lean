import IwaniecLinearSieve.Main.TheoremTwo
import IwaniecLinearSieve.EulerGamma.LemmaFive
import Mathlib.Data.Nat.ChineseRemainder

/-! Explicit interval envelopes throughout the whole compact parameter
range used in the quadratic-exponent rigidity argument. The primes in
this file are strictly below z, so an integer cutoff q uses z=q+1. -/
namespace IntervallesIwaniec687
open Real Finset IwaniecLinearSieve

noncomputable def count (k : ℕ) (v : ℤ) (N : ℕ) (z : ℝ) :=
  siftedCount k ((range N).val.map fun n : ℕ => v+n) z

noncomputable def rowCount (k N : ℕ) (z : ℝ) (a : ℕ → ℕ) : ℕ := by
  classical
  exact ((range N).filter fun n => ∀ p ∈ primesLTk k z, (n+1)%p ≠ a p%p).card

/-- The integer origin is independent of the length of the interval. -/
theorem rows_as_interval (k : ℕ) (z : ℝ) (a : ℕ → ℕ) :
    ∃ v : ℤ, ∀ N, rowCount k N z a = count k v N z := by
  classical
  let P := primesLTk k z
  have pr (p : ℕ) (hp : p ∈ P) := prime_of_mem_primesLTk hp
  have nz : ∀ p ∈ P, id p ≠ 0 := fun p hp => (pr p hp).ne_zero
  have pair : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq ne => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne
  let u := Nat.chineseRemainderOfFinset a id P nz pair
  refine ⟨1-(u.val:ℤ),?_⟩
  intro N
  have hc : count k (1-(u.val:ℤ)) N z =
      ((range N).filter fun n : ℕ => ∀ p ∈ primesLTk k z, ¬ (p:ℤ) ∣ 1-(u.val:ℤ)+(n:ℤ)).card := by
    rw [count,siftedCount,Multiset.countP_map,Finset.card_def,Finset.filter_val]
  rw [hc,rowCount]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply not_congr
  have uv : u.val ≡ a p [MOD p] := u.property p hp
  change n+1 ≡ a p [MOD p] ↔ (p:ℤ) ∣ 1-(u.val:ℤ)+(n:ℤ)
  rw [show 1-(u.val:ℤ)+(n:ℤ)=((n+1:ℕ):ℤ)-(u.val:ℤ) by push_cast; ring,← Nat.modEq_iff_dvd]
  exact ⟨fun hit => uv.trans hit.symm,fun hit => hit.symm.trans uv⟩

theorem lower : ∃ E : ℝ, 0 ≤ E ∧ ∀ k : ℕ, 1 ≤ k → ∀ (v : ℤ) (N : ℕ) (z : ℝ),
    1 < (N:ℝ) → 2 ≤ z → let s := log N/log z
    s ∈ Set.Icc (2:ℝ) 4 →
    (N:ℝ)*Rk k z*(2*exp eulerMascheroniConstant*log (s-1)/s-E*log (log (3*k))/log N) <
      count k v N z := by
  obtain ⟨c,cn,h⟩ := corollary_lower
  refine ⟨c,cn,?_⟩
  intro k hk v N z nlarge hz s hs
  have t := h k hk _ (N:ℝ) z nlarge
    (fun d _ _ => Main.abs_multiplesCount_interval_sub_le v N d) hz
  change (N:ℝ)*Rk k z*(1-fSieve s/s-c*log (log (3*k))/log N) < (count k v N z:ℝ) at t
  rw [fSieve_eq_of_mem_Icc hs] at t
  have positive : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have id : 1-(s-2*exp eulerMascheroniConstant*log (s-1))/s =
      2*exp eulerMascheroniConstant*log (s-1)/s := by field_simp [positive.ne'] <;> ring
  rwa [id] at t

theorem upper : ∃ E : ℝ, 0 ≤ E ∧ ∀ k : ℕ, 1 ≤ k → ∀ (v : ℤ) (N : ℕ) (z : ℝ),
    2 ≤ z → z ≤ (N:ℝ) → let s := log N/log z
    s ≤ 3 → (count k v N z:ℝ) <
      (N:ℝ)*Rk k z*(2*exp eulerMascheroniConstant/s+E*log (log (3*k))/log N) := by
  obtain ⟨c,cn,h⟩ := corollary_upper
  refine ⟨c,cn,?_⟩
  intro k hk v N z hz zn s hs
  have t := h k hk _ (N:ℝ) z
    (fun d _ _ => Main.abs_multiplesCount_interval_sub_le v N d) hz zn
  change (count k v N z:ℝ) <
    (N:ℝ)*Rk k z*(1+(FSieve s+max (3-s) 0)/s+c*log (log (3*k))/log N) at t
  have positive : 0 < s := div_pos (log_pos (by linarith)) (log_pos (by linarith))
  rw [FSieve_of_le_three hs,FSieve_three,max_eq_left (sub_nonneg.mpr hs)] at t
  have id : 1+(2*exp eulerMascheroniConstant-3+(3-s))/s =
      2*exp eulerMascheroniConstant/s := by field_simp [positive.ne'] <;> ring
  rwa [id] at t

/-- Effective dependence on the distance above the square. The constant
does not depend on the length, the sieve cutoff or the interval origin. -/
theorem near_square : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℤ) (N : ℕ) (z : ℝ),
    1 < (N:ℝ) → 2 ≤ z → log (N:ℝ)/log z ≤ 3 →
    C ≤ log (N:ℝ)-2*log z →
    (N:ℝ)*R z*((log N-2*log z)/(6*log z)) ≤ count 1 v N z := by
  obtain ⟨E,en,raw⟩ := lower
  let A := E*|log (log 3)|
  have an : 0 ≤ A := mul_nonneg en (abs_nonneg _)
  refine ⟨6*A,by positivity,?_⟩
  intro v N z np zp top margin
  let s := log (N:ℝ)/log z
  have lz : 0 < log z := log_pos (by linarith)
  have ln : 0 < log (N:ℝ) := log_pos np
  have sn : 2 ≤ s := (le_div_iff₀ lz).mpr (by linarith)
  have ds : s*log z=log N := div_mul_cancel₀ _ lz.ne'
  have upper : s ≤ 3 := top
  have lp : 0 < s-1 := by linarith
  have half : (s-2)/2 ≤ log (s-1) := by
    have h : (s-2)/(s-1) ≤ log (s-1) := by
      convert one_sub_inv_le_log_of_pos lp using 1
      field_simp [lp.ne']; ring
    apply le_trans _ h
    apply div_le_div_of_nonneg_left (by linarith) lp (by linarith)
  have expbig : 1 ≤ exp eulerMascheroniConstant := Real.one_le_exp (by
    linarith [one_half_lt_eulerMascheroniConstant])
  have gain : (s-2)/3 ≤ 2*exp eulerMascheroniConstant*log (s-1)/s := by
    apply (le_div_iff₀ (by linarith : 0<s)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right upper (show 0 ≤ s-2 by linarith),
      mul_le_mul_of_nonneg_right expbig (log_nonneg (by linarith : 1 ≤ s-1)),half]
  have err : E*log (log 3)/log N ≤ (s-2)/6 := by
    apply (div_le_iff₀ ln).mpr
    have small := mul_le_mul_of_nonneg_left (le_abs_self (log (log 3))) en
    change E*log (log 3) ≤ A at small
    have order : log z ≤ log (N:ℝ) := by linarith
    nlinarith only [small,margin,ds,mul_le_mul_of_nonneg_left order (show 0 ≤ s-2 by linarith)]
  have h := raw 1 le_rfl v N z np zp (show s ∈ Set.Icc (2:ℝ) 4 from ⟨sn,by linarith⟩)
  rw [Rk_one] at h
  norm_num only [Nat.cast_one,mul_one] at h
  have coeff : (log N-2*log z)/(6*log z)=(s-2)/6 := by
    field_simp [lz.ne']; nlinarith only [ds]
  rw [coeff]
  have bracket : (s-2)/6 ≤ 2*exp eulerMascheroniConstant*log (s-1)/s-
      E*log (log 3)/log N := by linarith only [gain,err]
  exact (mul_le_mul_of_nonneg_left bracket (mul_nonneg
    (Nat.cast_nonneg (α := ℝ) N) (R_pos z).le)).trans h.le

/-- Prescribing all classes below w still leaves at least half the local
Euler-product prediction on every interval of the cube length. -/
theorem cube : ∀ᶠ w : ℕ in Filter.atTop, ∀ v : ℤ,
    (w:ℝ)^3*R w/2 ≤ (count 1 v (w^3) w:ℝ) := by
  obtain ⟨E,En,h⟩ := lower
  have growth := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun w : ℕ => (w:ℝ)) Filter.atTop Filter.atTop)
  filter_upwards [growth.eventually_ge_atTop (10*E*log (log 3)),Filter.eventually_ge_atTop (2:ℕ)]
    with w big large
  have wr : (2:ℝ) ≤ w := by exact_mod_cast large
  have lp : 0 < log (w:ℝ) := log_pos (by linarith)
  have np : (1:ℝ) < (w:ℝ)^3 := one_lt_pow₀ (by linarith) (by decide)
  have eq : log (((w^3:ℕ):ℝ))/log w=3 := by
    rw [Nat.cast_pow,log_pow]
    push_cast
    field_simp
  intro v
  have t := h 1 le_rfl v (w^3) (w:ℝ) (by simpa using np) wr
  dsimp only at t
  rw [eq] at t
  have bound := t (by constructor <;> norm_num)
  rw [Rk_one,Nat.cast_pow,log_pow] at bound
  norm_num only [Nat.cast_one,mul_one,Nat.cast_ofNat,show (3:ℝ)-1=2 by norm_num] at bound
  have eg : (3/2:ℝ) ≤ exp eulerMascheroniConstant := by
    linarith [Real.add_one_le_exp eulerMascheroniConstant,one_half_lt_eulerMascheroniConstant]
  have coeff : (3/5:ℝ) ≤ 2*exp eulerMascheroniConstant*log 2/3 := by
    have h := mul_le_mul_of_nonneg_right eg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    nlinarith only [h,Real.log_two_gt_d9]
  have err : E*log (log 3)/(3*log (w:ℝ)) ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    change 10*E*log (log 3) ≤ log (w:ℝ) at big
    linarith
  have coeff' := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤
      2*exp eulerMascheroniConstant*log 2/3-E*log (log 3)/(3*log (w:ℝ)) by linarith)
    (mul_nonneg (show 0 ≤ (w:ℝ)^3 by positivity) (R_pos w).le)
  exact (by simpa only [mul_one_div] using coeff' : (w:ℝ)^3*R w/2 ≤ _).trans bound.le

theorem cube_rows : ∀ᶠ w : ℕ in Filter.atTop, ∀ a : ℕ → ℕ,
    (w:ℝ)^3*R w/2 ≤ (rowCount 1 (w^3) w a:ℝ) := by
  filter_upwards [cube] with w h
  intro a
  obtain ⟨v,agree⟩ := rows_as_interval 1 (w:ℝ) a
  rw [agree]
  exact h v

/-- Same lower bound with the inclusive cutoff and interval of the
catalogue. At a composite endpoint the two prime conventions coincide. -/
theorem cube_inclusive : ∀ᶠ w : ℕ in Filter.atTop, ¬w.Prime → ∀ a : ℕ → ℕ,
    (w:ℝ)^3*(∏ p ∈ w.primesLE, (1-(p:ℝ)⁻¹))/2 ≤
      (((Finset.Icc 1 (w^3)).filter (fun n => ∀ p ∈ w.primesLE, n%p ≠ a p%p)).card:ℝ) := by
  classical
  filter_upwards [cube_rows] with w h
  intro composite a
  have cut : primesLT (w:ℝ)=w.primesLE := by
    ext p
    rw [mem_primesLT,Nat.mem_primesLE,Nat.cast_lt]
    constructor
    · rintro ⟨pr,lt⟩; exact ⟨lt.le,pr⟩
    · rintro ⟨le,pr⟩; exact ⟨pr,lt_of_le_of_ne le (fun eq => composite (eq ▸ pr))⟩
  have mapped : rowCount 1 (w^3) w a =
      ((Finset.Icc 1 (w^3)).filter (fun n => ∀ p ∈ w.primesLE, n%p ≠ a p%p)).card := by
    unfold rowCount
    rw [primesLTk_one,cut]
    apply Finset.card_bij (fun n _ => n+1)
    · intro n hn
      obtain ⟨up,avoid⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Finset.mem_range.mp up⟩,avoid⟩
    · intro i _ j _ eq; omega
    · intro n hn
      obtain ⟨interval,avoid⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp interval
      have restore : n-1+1=n := by omega
      exact ⟨n-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [restore]⟩,restore⟩
  simpa only [R,cut,mapped] using h a

theorem rows_at_inclusive (w N : ℕ) (a : ℕ → ℕ) :
    ∃ v : ℤ, count 1 v N ((w+1:ℕ):ℝ) =
      ((Finset.Icc 1 N).filter (fun n => ∀ p ∈ w.primesLE, n%p ≠ a p%p)).card := by
  classical
  obtain ⟨v,eqn⟩ := rows_as_interval 1 ((w+1:ℕ):ℝ) a
  refine ⟨v,?_⟩
  rw [← eqn,rowCount,primesLTk_one]
  have cut : primesLT ((w+1:ℕ):ℝ)=w.primesLE := by
    ext p
    rw [mem_primesLT,Nat.mem_primesLE,Nat.cast_lt]
    constructor
    · rintro ⟨prime, lt⟩
      exact ⟨Nat.lt_succ_iff.mp lt, prime⟩
    · rintro ⟨le, prime⟩
      exact ⟨prime, Nat.lt_succ_iff.mpr le⟩
  rw [cut]
  apply Finset.card_bij (fun n _ => n+1)
  · intro n hn
    obtain ⟨up,avoid⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Finset.mem_range.mp up⟩,avoid⟩
  · intro i _ j _ eq; omega
  · intro n hn
    obtain ⟨h,avoid⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp h
    have restore : n-1+1=n := by omega
    exact ⟨n-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [restore]⟩,restore⟩

/-- The inclusive floor of the prime bound is allowed to be prime. -/
theorem lower_inclusive : ∃ E : ℝ, 0 ≤ E ∧ ∀ (w N : ℕ) (a : ℕ → ℕ),
    1 < (N:ℝ) → 1 ≤ w → let z : ℝ := ((w+1:ℕ):ℝ)
    let s := log N/log z
    s ∈ Set.Icc (2:ℝ) 4 →
      (N:ℝ)*R z*(2*exp eulerMascheroniConstant*log (s-1)/s-E*log (log 3)/log N) <
        (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ w.primesLE, n%p ≠ a p%p)).card:ℝ) := by
  obtain ⟨E,en,h⟩ := lower
  refine ⟨E,en,?_⟩
  intro w N a hn hw z s hs
  obtain ⟨v,eqn⟩ := rows_at_inclusive w N a
  have hz : 2 ≤ z := by dsimp [z]; exact_mod_cast (show 2 ≤ w+1 by omega)
  have res := h 1 le_rfl v N z hn hz hs
  simpa only [Rk_one,Nat.cast_one,mul_one,eqn,z] using res

end IntervallesIwaniec687
#print axioms IntervallesIwaniec687.rows_as_interval
#print axioms IntervallesIwaniec687.lower
#print axioms IntervallesIwaniec687.upper
#print axioms IntervallesIwaniec687.cube
#print axioms IntervallesIwaniec687.cube_rows
#print axioms IntervallesIwaniec687.cube_inclusive
#print axioms IntervallesIwaniec687.lower_inclusive
