import SerieResolueNatif687

namespace SommeResolvante687
open Set Filter MeasureTheory OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission
open SerieResolue687
local notation "F" => Resolvante687.resolvent

private theorem growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S b : ℝ}, 0 ≤ S →
    1 ≤ b → b ≤ 2 → F S b ≤ C*(1+S)^2 := by
  let v := fun b => F 0 b + F 1 b + F 2 b
  have hc : ContinuousOn v (Icc 1 2) := by
    intro x hx
    have xn : x ≠ 0 := ne_of_gt (zero_lt_one.trans_le hx.1)
    apply ContinuousAt.continuousWithinAt
    unfold v Resolvante687.resolvent
    fun_prop (disch := first | exact xn | positivity)
  obtain ⟨b0,hb0,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  refine ⟨2*v b0, ?_, ?_⟩
  · dsimp [v]
    linarith only [resolvent_nonneg (S := 0) (by norm_num) hb0.1 hb0.2,
      resolvent_nonneg (S := 1) (by norm_num) hb0.1 hb0.2,
      resolvent_nonneg (S := 2) (by norm_num) hb0.1 hb0.2]
  · intro S b hs hb1 hb2
    have interp : F S b = (S-1)*(S-2)/2 * F 0 b +
        S*(2-S)*F 1 b + S*(S-1)/2*F 2 b := by unfold Resolvante687.resolvent; ring
    have u := sq_nonneg S
    have p0 := resolvent_nonneg (S := 0) (by norm_num) hb1 hb2
    have p1 := resolvent_nonneg (S := 1) (by norm_num) hb1 hb2
    have p2 := resolvent_nonneg (S := 2) (by norm_num) hb1 hb2
    have h0 : (S-1)*(S-2)/2 ≤ 2*(1+S)^2 := by nlinarith
    have h1 : S*(2-S) ≤ 2*(1+S)^2 := by nlinarith
    have h2 : S*(S-1)/2 ≤ 2*(1+S)^2 := by nlinarith
    have hv : v b ≤ v b0 := hmax ⟨hb1,hb2⟩
    have hv' := mul_le_mul_of_nonneg_right hv (sq_nonneg (1+S))
    dsimp [v] at hv'
    nlinarith only [interp, mul_le_mul_of_nonneg_right h0 p0,
      mul_le_mul_of_nonneg_right h1 p1, mul_le_mul_of_nonneg_right h2 p2, hv']

private noncomputable def remainder (n : ℕ) (S b : ℝ) : ℝ :=
  F S b - ∑ k ∈ Finset.range n, scalarTailMass k S b

private theorem mass_cont (k : ℕ) (S : ℝ) : Continuous (fun x => scalarTailMass k (S+x) x) :=
  (scalarTailMass_continuous k).comp (by fun_prop : Continuous (fun x : ℝ => (S+x,x)))

private theorem rem_cont (n : ℕ) (S : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    ContinuousOn (fun x => remainder n (S+x) x/x) (uIcc 1 b) := by
  intro x hx
  rw [uIcc_of_le hb] at hx
  have xn : x ≠ 0 := ne_of_gt (zero_lt_one.trans_le hx.1)
  apply ContinuousAt.continuousWithinAt
  unfold remainder
  apply ContinuousAt.div _ continuousAt_id xn
  apply ContinuousAt.sub
  · unfold Resolvante687.resolvent
    fun_prop (disch := first | exact xn | positivity)
  · exact (continuous_finsetSum _ (fun k _ => mass_cont k S)).continuousAt

private theorem step (n : ℕ) {S b : ℝ} (hs : 0 ≤ S) (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    remainder (n+1) S b = ∫ x : ℝ in 1..b, remainder n (S+x) x/x := by
  have hp {x : ℝ} (hx : x ∈ uIcc (1:ℝ) b) : x ≠ 0 := by
    rw [uIcc_of_le h1] at hx
    exact ne_of_gt (zero_lt_one.trans_le hx.1)
  have c (k : ℕ) : ContinuousOn (fun x : ℝ => scalarTailMass k (S+x) x/x) (uIcc 1 b) :=
    (mass_cont k S).continuousOn.div continuousOn_id (fun _ hx => hp hx)
  have f : ContinuousOn (fun x : ℝ => F (S+x) x/x) (uIcc 1 b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx' := hp hx
    unfold Resolvante687.resolvent
    fun_prop (disch := first | exact hx' | positivity)
  unfold remainder
  rw [Finset.sum_range_succ', balance hs h1 h2]
  simp_rw [scalarTailMass_succ _ hs h1 h2]
  simp_rw [sub_div, Finset.sum_div]
  have sums : IntervalIntegrable (fun x : ℝ => ∑ i ∈ Finset.range n,
      scalarTailMass i (S+x) x/x) volume 1 b := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.range n) (fun k _ => (c k).intervalIntegrable (μ := volume)))
  rw [intervalIntegral.integral_sub f.intervalIntegrable sums,
    intervalIntegral.integral_finsetSum (fun k _ => (c k).intervalIntegrable)]
  ring

private theorem bound {C : ℝ} (hc : 0 ≤ C) (cap : ∀ {S b : ℝ}, 0 ≤ S →
    1 ≤ b → b ≤ 2 → F S b ≤ C*(1+S)^2) (n : ℕ) {S b : ℝ}
    (hs : 0 ≤ S) (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    remainder n S b ≤ C*(1+S)^2*9^n*orderedMass n b := by
  induction n generalizing S b with
  | zero => simpa [remainder,orderedMass] using cap hs h1 h2
  | succ n ih =>
    let K := C*(1+S)^2*9^(n+1)
    rw [step n hs h1 h2]
    change _ ≤ K*orderedMass (n+1) b
    rw [orderedMass,baseCutoff_on h1 h2, ← intervalIntegral.integral_const_mul]
    have c : Continuous (fun x : ℝ => K*(orderedMass n x/max 1 x)) :=
      continuous_const.mul ((orderedMass_continuous n).div (continuous_const.max continuous_id)
        (fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))))
    apply intervalIntegral.integral_mono_on h1 (rem_cont n S h1).intervalIntegrable
      (c.intervalIntegrable _ _)
    intro x hx
    rw [max_eq_right hx.1]
    have xp : 0 < x := zero_lt_one.trans_le hx.1
    have x2 := hx.2.trans h2
    have cmp := ih (by linarith : 0 ≤ S+x) hx.1 x2
    have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+(S+x))
      (by linarith : 1+(S+x) ≤ 3*(1+S)) 2
    have large : C*(1+(S+x))^2*9^n ≤ K := by
      calc
        _ ≤ C*(3*(1+S))^2*9^n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left sq hc) (by positivity)
        _ = K := by dsimp [K]; rw [pow_succ (9:ℝ) n]; ring
    have h := div_le_div_of_nonneg_right
      (cmp.trans (mul_le_mul_of_nonneg_right large (orderedMass_nonnegative n x))) xp.le
    simpa only [mul_div_assoc] using h

/-- The positive cubic Volterra solution equals its full iterated series. -/
theorem series_eq {S b : ℝ} (hs : 0 ≤ S) (h1 : 1 ≤ b) (h2 : b ≤ 2) :
    HasSum (fun k : ℕ => scalarTailMass k S b) (F S b) := by
  obtain ⟨C,hc,cap⟩ := growth
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => scalarTailMass_nonnegative k S b) _).mpr
  let W := C*(1+S)^2
  have lim : Tendsto (fun n : ℕ => W*((9*Real.log b)^n/(n.factorial:ℝ))) atTop (nhds 0) := by
    simpa using (Real.summable_pow_div_factorial (9*Real.log b)).tendsto_atTop_zero.const_mul W
  have rem : Tendsto (fun n => remainder n S b) atTop (nhds 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (partial_le n hs h1 h2)) ?_ lim
    intro n
    have h := bound hc cap n hs h1 h2
    rw [orderedMass_eq n h1 h2] at h
    rw [mul_pow]
    dsimp [W]
    convert h using 1 <;> ring
  have finish := (tendsto_const_nhds (x := F S b)).sub rem
  simpa [remainder] using finish

end SommeResolvante687
#print axioms SommeResolvante687.series_eq
