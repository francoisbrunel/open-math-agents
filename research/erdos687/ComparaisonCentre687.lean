import SourceCentre687
import OrdreCentre687
import TransfertOrdreCentre687

namespace ComparaisonCentre687
open Filter Finset InverseFenetreCentre687

private theorem upper :
    ∀ᶠ x : ℕ in atTop, (Erdos687.Y x:ℝ)≤(x:ℝ)^2/(Real.log x)^2 := by
  obtain ⟨c,cp,stock⟩ := StockSource687.normalize_source
    (StockSource687.source_of_interface SourcePubliee687.source_bound)
  have inf := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [inf.eventually stock,(Real.tendsto_log_atTop.comp inf).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with x hx logs xn
  let T := StockSource687.height x
  change 2≤Real.log (x:ℝ) at logs
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have lp : 0<Real.log (x:ℝ) := by linarith
  have jpos : 0<Real.log (Real.log (x:ℝ)) := Real.log_pos (by linarith)
  have raw : (T:ℝ)≤(x:ℝ)^2/(Real.log x)^2 := Nat.floor_le (by positivity)
  have positive : 0<T := by
    change 1 ≤ ⌊(x:ℝ)^2/(Real.log x)^2⌋₊
    apply (Nat.le_floor_iff (by positivity : (0:ℝ)≤(x:ℝ)^2/(Real.log x)^2)).mpr
    push_cast
    apply (one_le_div (sq_pos_of_pos lp)).mpr
    have le : Real.log (x:ℝ) ≤ x := by linarith [Real.log_le_sub_one_of_pos xp]
    gcongr
  apply le_trans _ raw
  suffices Erdos687.Y x < T by exact_mod_cast this.le
  by_contra! tooLong
  obtain ⟨a,cover⟩ := Extension687.optimal_cover x
  have got := hx a
  rw [Nat.floor_natCast] at got
  have tpos : (0:ℝ)<T := by exact_mod_cast positive
  change c*((T:ℝ)*Real.log (Real.log (x:ℝ))/(Real.log x)^2) ≤ _ at got
  have existsSite : 0<(Transfert687.survivors x T a).card := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0<c*((T:ℝ)*Real.log (Real.log (x:ℝ))/(Real.log x)^2)) got
  obtain ⟨n,hn⟩ := card_pos.mp existsSite
  obtain ⟨hn,avoid⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  obtain ⟨p,cap,prime,hit⟩ := cover n (mem_Icc.mpr ⟨lo,hi.trans tooLong⟩)
  exact avoid p (Nat.mem_primesLE.mpr ⟨cap,prime⟩) hit

/-- The unrestricted extremal length is bounded by a constant times
the protected radius after a fixed dilation, at all large cutoffs. -/
theorem comparison : ∀ᶠ x : ℕ in atTop,
    Erdos687.Y x ≤ 3*RayonCatalogue687.radius (128*x) := by
  have big : ∀ᶠ x : ℕ in atTop, x≤Erdos687.Y x := by
    filter_upwards [Croissance687.superlinear.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
      with x lower hx
    have xp : (0:ℝ)<x := by exact_mod_cast hx
    exact_mod_cast (one_le_div xp).mp lower
  obtain ⟨C,cp,source⟩ := SourceCentre687.plant (by norm_num : (0:ℝ)<2048)
  apply OrdreCentre687.comparison _ _ cp big upper
    (fun x hx => Comptage687.prime_count_eight hx)
  filter_upwards [source] with z hz
  intro x y zx xy th xh short span fresh
  exact hz x y (Erdos687.Y x) zx xy th xh short span fresh (Extension687.optimal_cover x)

open scoped Asymptotics in
theorem order {f : ℕ → ℝ} (stable : (fun x : ℕ => f (128*x)) =O[atTop] f)
    (centered : (fun x : ℕ => (RayonCatalogue687.radius x:ℝ)) =Θ[atTop] f) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =Θ[atTop] f :=
  TransfertOrdreCentre687.order RayonCatalogue687.radius_le_Y comparison stable centered

end ComparaisonCentre687
#print axioms ComparaisonCentre687.comparison
#print axioms ComparaisonCentre687.order
