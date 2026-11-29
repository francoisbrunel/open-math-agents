import LogarithmePrive687
import PointsPrivesCrible687
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace IntegralePrivee687
open Set MeasureTheory intervalIntegral PointsPrivesCrible687
noncomputable section

private def density (s : ℝ) := Real.log (1+s)/(2+s)
def primitive (t : ℝ) := ∫ s in 0..t, density s
def kernel (t : ℝ) := 2*t/(9-t^2)
private def grid (i : ℕ) : ℚ := (i:ℚ)/128
private def inner (i : ℕ) : ℚ := ((rectangles i).1:ℚ)/(128*10000000)
private def outer (i : ℕ) : ℚ := ((rectangles i).2:ℚ)/(128*10000000)
private def maj (t : ℝ) := 2*t/(2+t)^2+(8/9)*t^3/(2+t)^4

private theorem maj_mono {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤2) :
    maj x ≤ maj y := by
  have dx : 0<2+x := by linarith
  have dy : 0<2+y := by linarith
  have prod : x*y ≤ 4 := by
    exact (mul_le_mul (xy.trans hy) hy (hx.trans xy) (by norm_num)).trans (by norm_num)
  have a : x/(2+x)^2 ≤ y/(2+y)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos dx) (sq_pos_of_pos dy)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr prod)]
  have b : x/(2+x) ≤ y/(2+y) := (div_le_div_iff₀ dx dy).mpr (by nlinarith)
  have eqn (t : ℝ) (h : 0<2+t) : maj t =
      2*(t/(2+t)^2)+(8/9)*(t/(2+t)^2)*(t/(2+t))^2 := by
    unfold maj
    field_simp
    <;> ring
  rw [eqn x dx,eqn y dy]
  have non : 0 ≤ x/(2+x) := div_nonneg hx dx.le
  have eight : (0:ℝ) ≤ 8/9 := by norm_num
  exact add_le_add (mul_le_mul_of_nonneg_left a (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left a eight) (pow_le_pow_left₀ non b 2)
      (sq_nonneg _) (mul_nonneg eight (div_nonneg (hx.trans xy) (sq_nonneg _))))

private theorem ker_mono {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤2) :
    kernel x ≤ kernel y := by
  have sq : x*x ≤ y*y := mul_self_le_mul_self hx xy
  have ys : y*y ≤ 2*2 := mul_self_le_mul_self (hx.trans xy) hy
  unfold kernel
  apply (div_le_div_iff₀ (by nlinarith) (by nlinarith)).mpr
  have hxy := mul_nonneg hx (hx.trans xy)
  nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (show 0≤9+x*y by linarith)]

private theorem increment (i : ℕ) :
    inner i+majorant (grid (i+1))/128 ≤ inner (i+1) ∧
    outer i+(inner (i+1)* (2*grid (i+1))/(9-(grid (i+1))^2))/128 ≤ outer (i+1) := by
  let t := grid (i+1)
  have eqn : ((i:ℚ)+1)/128=t := by simp [t,grid]
  have h := Int.le_ceil (10000000*majorant t)
  have j := Int.le_ceil (10000000*(inner (i+1)*(2*t)/(9-t^2)))
  constructor
  · simp only [inner,rectangles,eqn,Int.cast_add]
    change _ + majorant t /128 ≤ _
    linarith only [h]
  · change outer i + (inner (i+1)*(2*t)/(9-t^2))/128 ≤ _
    have recur : outer (i+1)= outer i +
        (⌈10000000*(inner (i+1)*(2*t)/(9-t^2))⌉:ℤ)/(128*10000000:ℚ) := by
      simp [outer,inner,rectangles,t,grid,Int.cast_add,add_div]
    rw [recur]
    linarith only [j]

private theorem integral_step {f : ℝ → ℝ} (cont : ContinuousOn f (Icc 0 2))
    {i : ℕ} (hi : i<256) {b : ℝ}
    (point : ∀ x ∈ Icc (grid i:ℝ) (grid (i+1):ℝ), f x ≤ b) :
    (∫ x in (grid i:ℝ)..(grid (i+1):ℝ), f x) ≤ b/128 := by
  have range' : Icc (grid i:ℝ) (grid (i+1):ℝ) ⊆ Icc 0 2 := by
    intro x hx
    obtain ⟨lo,top⟩ := hx
    norm_num [grid] at lo top
    constructor
    · have := Nat.cast_nonneg (α:=ℝ) i
      linarith
    · have : (i:ℝ) ≤255 := by exact_mod_cast (by omega : i≤255)
      linarith
  have increasing : (grid i:ℝ) ≤ (grid (i+1):ℝ) := by norm_num [grid]; linarith
  have integ : IntervalIntegrable f volume (grid i:ℝ) (grid (i+1):ℝ) :=
    (cont.mono range').intervalIntegrable_of_Icc increasing
  have h := integral_mono_on increasing integ (intervalIntegrable_const (c:=b)) point
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  convert h using 1 <;> norm_num [grid] <;> ring

private theorem den_cont : ContinuousOn density (Icc 0 2) := by
  apply ContinuousOn.div
  · apply ContinuousOn.log (continuousOn_const.add continuousOn_id)
    intro x hx
    change 1+x ≠ 0
    linarith [hx.1]
  · fun_prop
  · intro x hx
    linarith [hx.1]

private theorem prim_cont : ContinuousOn primitive (Icc 0 2) := by
  unfold primitive
  have h : ContinuousOn density (uIcc 0 2) := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤2)] using den_cont
  simpa only [primitive,uIcc_of_le (by norm_num : (0:ℝ)≤2)] using
    (continuousOn_primitive_interval (μ:=volume) h.integrableOn_Icc)

private theorem primitive_mono {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤2) :
    primitive x ≤ primitive y := by
  have integ {u v : ℝ} (a : 0≤u) (b : u≤v) (c : v≤2) :
      IntervalIntegrable density volume u v :=
    (den_cont.mono (Icc_subset_Icc a c)).intervalIntegrable_of_Icc b
  have plus := integral_add_adjacent_intervals (integ le_rfl hx (xy.trans hy)) (integ hx xy hy)
  have non := integral_nonneg (μ:=volume) xy (f:=density) (fun u hu =>
    div_nonneg (Real.log_nonneg (by linarith [hu.1])) (by linarith [hu.1]))
  unfold primitive
  linarith only [plus,non]

theorem grid_bounds (i : ℕ) (hi : i≤256) :
    primitive (grid i:ℝ) ≤ (inner i:ℝ) ∧
    (∫ x in 0..(grid i:ℝ), primitive x*kernel x) ≤ (outer i:ℝ) := by
  have ker : ContinuousOn kernel (Icc 0 2) := by
    apply ContinuousOn.div <;> try fun_prop
    intro x hx
    have h := mul_self_le_mul_self hx.1 hx.2
    nlinarith
  have gc : ContinuousOn (fun x => primitive x*kernel x) (Icc 0 2) := prim_cont.mul ker
  induction i with
  | zero => simp [grid,inner,outer,rectangles,primitive]
  | succ i ih =>
    have small : i<256 := by omega
    obtain ⟨hI,hJ⟩ := ih (by omega)
    let x : ℝ := grid i
    let y : ℝ := grid (i+1)
    have hx : 0 ≤ x := by dsimp [x,grid]; positivity
    have step : x ≤ y := by norm_num [x,y,grid]; linarith
    have hy : y≤2 := by
      dsimp [y,grid]
      push_cast
      have : (i:ℝ) ≤255 := by exact_mod_cast (by omega : i≤255)
      linarith
    have adj (f : ℝ → ℝ) (cf : ContinuousOn f (Icc 0 2)) :
        (∫ u in 0..y, f u)=(∫ u in 0..x, f u)+(∫ u in x..y, f u) :=
      (integral_add_adjacent_intervals
        ((cf.mono (Icc_subset_Icc le_rfl (step.trans hy))).intervalIntegrable_of_Icc hx)
        ((cf.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc step)).symm
    have ordinate : maj y = (majorant (grid (i+1)):ℝ) := by
      simp [maj,majorant,y]
    obtain ⟨incI,incJ⟩ := increment i
    have ir : primitive y ≤ (inner (i+1):ℝ) := by
      change (∫ u in 0..y, density u) ≤ _
      rw [adj _ den_cont]
      have local' := integral_step den_cont small (b:=maj y) (fun u hu =>
        (LogarithmePrive687.upper u (hx.trans hu.1) (hu.2.trans hy)).trans
           (maj_mono (hx.trans hu.1) hu.2 hy))
      rw [ordinate] at local'
      have inc : (inner i:ℝ)+(majorant (grid (i+1)):ℝ)/128 ≤ (inner (i+1):ℝ) := by exact_mod_cast incI
      exact (add_le_add hI local').trans inc
    refine ⟨ir,?_⟩
    change (∫ u in 0..y, primitive u*kernel u) ≤ _
    rw [adj _ gc]
    have nonK (u : ℝ) (hu : u ∈ Icc x y) : 0 ≤ kernel u := by
      have h := mul_self_le_mul_self (hx.trans hu.1) (hu.2.trans hy)
      unfold kernel
      exact div_nonneg (by linarith [hu.1]) (by nlinarith)
    have nonI : 0 ≤ (inner (i+1):ℝ) :=
      (show primitive 0 ≤ primitive y from primitive_mono le_rfl (hx.trans step) hy).trans ir
        |> (by simpa [primitive] using ·)
    have local' := integral_step gc small (b:=(inner (i+1):ℝ)*kernel y) (fun u hu =>
      mul_le_mul ((primitive_mono (hx.trans hu.1) hu.2 hy).trans ir)
        (ker_mono (hx.trans hu.1) hu.2 hy) (nonK u hu) nonI)
    have inc : (outer i:ℝ)+(inner (i+1):ℝ)*kernel y/128 ≤ (outer (i+1):ℝ) := by
      dsimp only [kernel,y]
      push_cast at *
      convert (Rat.cast_le.mpr incJ : (_:ℝ) ≤ _) using 1 <;> push_cast <;> ring
    exact (add_le_add hJ local').trans inc

theorem bound : (∫ x in 0..2, primitive x*kernel x) < (153:ℝ)/1000 := by
  have h := (grid_bounds 256 (by omega)).2
  norm_num [grid] at h
  have q : outer 256 < 153/1000 := rectangles_bound
  have bound' : (outer 256:ℝ) < ((153/1000:ℚ):ℝ) := Rat.cast_lt.mpr q
  exact h.trans_lt (bound'.trans_le (by norm_num))

theorem coefficient : (1:ℝ)/1000 <
    2*(Real.log (7/6:ℝ) - ∫ x in 0..2, primitive x*kernel x) := by
  linarith only [LogarithmePrive687.lower,bound]

end
end IntegralePrivee687
#print axioms IntegralePrivee687.bound
#print axioms IntegralePrivee687.coefficient
