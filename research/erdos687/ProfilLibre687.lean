import SurplusLibre687
import StockFinalQuantifie687

namespace ProfilLibre687
open Filter GainVariable687 Transfert687 SurvieTotale687
open scoped Topology

theorem survivors_bound {d q : ℝ} (hd : 0 < d) (hh : d ≤ 1/2) (hq : 0 ≤ q)
    (room : 2*d+q < SurplusLibre687.limit) :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ, q*stockUnit d x ≤
      ((survivors x (length d x) a).card:ℝ) := by
  obtain ⟨b,sb,br⟩ := exists_between room
  have bp := (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hd) hq).trans sb
  let gap := fun e : ℝ => (1-e)^3*b - q - (1+e)*d*((2+e)*(1+e)/(1-e))
  have continuous : ContinuousAt gap 0 := by
    dsimp [gap]
    fun_prop (disch := norm_num)
  have gpos : 0 < gap 0 := by dsimp [gap]; linarith
  have eventual : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1 ∧ 0 < gap e :=
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (continuous.tendsto.eventually (Ioi_mem_nhds gpos))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ep, eu, good⟩ := (right.and eventual).exists
  change 0 < e at ep
  change 0 < (1-e)^3*b - q - (1+e)*d*((2+e)*(1+e)/(1-e)) at good
  have er : 0 < 1-e := by linarith
  let K := (2+e)*(1+e)/(1-e)
  have hk : 0 < K := by dsimp [K]; positivity
  have stock := StockAsymptotique687.stock bp er (by linarith)
    (SurplusLibre687.source_of_lt bp br) hd hh
  have h := StockFinalQuantifie687.after_band (κ := 1+e) (by linarith) hk hd hh stock
    (ProgressionParametree687.uniform_progression_with (θ := e) (η := e)
      ep eu ep hd hh)
  have inf := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  filter_upwards [h,inf.eventually_ge_atTop 2] with x hx hl
  intro a
  have big : 2 ≤ Real.log (x:ℝ) := hl
  have nL : 0 ≤ Real.log (x:ℝ) := by linarith
  have nn : 0 ≤ stockUnit d x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) nL)
      (div_nonneg (Real.log_nonneg (by linarith)) nL)
  apply (mul_le_mul_of_nonneg_right _ nn).trans (hx a)
  dsimp only [K]
  linarith only [good]

end ProfilLibre687

#print axioms ProfilLibre687.survivors_bound
