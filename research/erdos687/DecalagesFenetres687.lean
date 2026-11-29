import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace DecalagesFenetres687
open Finset

variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ]

/-- A product of one-window exponential moment bounds yields one common
schedule of shifts that works simultaneously for all arithmetic tests. -/
theorem schedule (X : κ → ι → σ → ℝ) (t : ℝ) (scale threshold : κ → ℝ)
    (mgf : ∀ k i, (∑ s, Real.exp (t*X k i s)) ≤ (Fintype.card σ:ℝ)*scale k)
    (budget : ∑ k, Real.exp (-t*threshold k) * ((Fintype.card σ:ℝ)*scale k)^(Fintype.card ι) <
      (Fintype.card (ι → σ):ℝ)) (time : 0<t) :
    ∃ f : ι → σ, ∀ k, (∑ i,X k i (f i)) < threshold k := by
  classical
  let V (f : ι → σ) (k : κ) := Real.exp (-t*threshold k) * ∏ i,Real.exp (t*X k i (f i))
  have count : (∑ f : ι → σ, ∑ k,V f k) < (Fintype.card (ι → σ):ℝ) := by
    rw [sum_comm]
    apply lt_of_le_of_lt _ budget
    apply sum_le_sum
    intro k _
    simp only [V,←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc
      (∑ f : ι → σ, ∏ i,Real.exp (t*X k i (f i))) =
        ∏ i,∑ s : σ,Real.exp (t*X k i s) :=
          (Fintype.prod_sum (κ := fun _ : ι => σ) (fun i s => Real.exp (t*X k i s))).symm
      _ ≤ ∏ _i : ι, (Fintype.card σ:ℝ)*scale k := prod_le_prod₀
        (fun i _ => sum_nonneg (fun s _ => (Real.exp_pos _).le)) (fun i _ => mgf k i)
      _ = ((Fintype.card σ:ℝ)*scale k)^(Fintype.card ι) := by simp
  by_contra! fail
  have all (f : ι → σ) : (1:ℝ) ≤ ∑ k,V f k := by
    obtain ⟨k,hk⟩ := fail f
    have one : (1:ℝ)≤V f k := by
      simp only [V,←Real.exp_sum,←Real.exp_add,←mul_sum]
      exact Real.one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left hk time.le])
    have nn (j : κ) : 0≤V f j := mul_nonneg (Real.exp_pos _).le
      (prod_nonneg fun i _ => (Real.exp_pos _).le)
    exact one.trans (single_le_sum (fun j _ => nn j) (mem_univ k))
  have total := sum_le_sum (fun (f : ι → σ) _ => all f) (s := univ)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  linarith

/-- Secant-line estimate used to obtain the exponential moment from a
uniform cap and an ordinary mean. -/
theorem chord {s u : ℝ} (lo : 0≤u) (hi : u≤1) :
    Real.exp (s*u) ≤ 1+(Real.exp s-1)*u := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    (show 0≤1-u by linarith) lo (show 1-u+u=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  convert h using 1 <;> ring

end DecalagesFenetres687
#print axioms DecalagesFenetres687.schedule
#print axioms DecalagesFenetres687.chord
