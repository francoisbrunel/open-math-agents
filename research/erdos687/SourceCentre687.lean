import CritereCentre687
import RayonCatalogue687

namespace SourceCentre687
open Filter Finset

/-- Quantitative center planting from the published source theorem.
All survivor and energy hypotheses are discharged here. -/
theorem plant {B : ℝ} (bp : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ z : ℕ in atTop, ∀ x y H : ℕ,
      z≤x → x≤y → StockSource687.height z ≤ H → x≤2*H → H≤x*x →
      (H:ℝ)≤B*(StockSource687.height z) →
      C*z/(Real.log z*Real.log (Real.log (z:ℝ))) < ((y.primesLE\x.primesLE).card:ℝ) →
      Green46.IsCoveredByResidues x H →
      (H-StockSource687.height z)/2 ≤ RayonCatalogue687.radius y := by
  obtain ⟨c,cp,source⟩ := StockSource687.normalize_source
    (StockSource687.source_of_interface SourcePubliee687.source_bound)
  refine ⟨(4*B+64*B^2)/c,by positivity,?_⟩
  have inf := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have slow := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : 0<(1:ℝ))).comp_tendsto inf).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [inf.eventually source,slow,(Real.tendsto_log_atTop.comp inf).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with z stock limit large hz
  intro x y H zx xy th xh short span fresh cover
  obtain ⟨a,covered⟩ := cover
  change 2≤Real.log (z:ℝ) at large
  have zp : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have lp : 0<Real.log (z:ℝ) := by linarith
  have raw : (StockSource687.height z:ℝ) ≤ (z:ℝ)^2/(Real.log z)^2 :=
    Nat.floor_le (by positivity)
  have tp : 0<StockSource687.height z := by
    change 1 ≤ ⌊(z:ℝ)^2/(Real.log z)^2⌋₊
    apply (Nat.le_floor_iff (by positivity : (0:ℝ)≤(z:ℝ)^2/(Real.log z)^2)).mpr
    have le : Real.log (z:ℝ) ≤ z := by linarith [Real.log_le_sub_one_of_pos zp]
    push_cast
    apply (one_le_div (sq_pos_of_pos lp)).mpr
    gcongr
  have logs : (Real.log (z:ℝ))^3 ≤ z := by
    simpa only [Function.comp_apply,Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lp.le 3),abs_of_nonneg zp.le,one_mul] using limit
  apply RayonCatalogue687.le_radius
  apply CritereCentre687.at_height a cp bp hz zx xy tp th xh short span raw logs
    (Real.log_pos (by linarith)) _ _ fresh
  · intro n hn
    obtain ⟨p,px,pr,hit⟩ := covered n hn
    exact ⟨p,Nat.mem_primesLE.mpr ⟨px,pr⟩,hit⟩
  · intro b
    have sb := stock b
    rw [Nat.floor_natCast] at sb
    simpa only [Transfert687.survivors,CentreSurPrimes687.survivors,mul_div_assoc,mul_assoc] using sb

end SourceCentre687
#print axioms SourceCentre687.plant
