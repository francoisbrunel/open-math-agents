import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace MomentsDecalages687
open Finset

/-- Upper triangle of the pair moment. Each positive difference can
occur at most once for a fixed first site. -/
theorem differences (S : Finset ℕ) {H : ℕ} (inside : ∀ n∈S, n≤H)
    (F : ℕ → ℝ) (nonneg : ∀ h, 0≤F h) :
    (∑ n ∈ S, ∑ m ∈ S.filter (n<·), F (m-n)) ≤
      (S.card:ℝ)*(∑ h ∈ Icc 1 H, F h) := by
  have one (n : ℕ) : (∑ m ∈ S.filter (n<·), F (m-n)) ≤ ∑ h ∈ Icc 1 H, F h := by
    let D := (S.filter (n<·)).image (fun m => m-n)
    have sub : D ⊆ Icc 1 H := by
      intro h hh
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hh
      obtain ⟨hs, gt⟩ := mem_filter.mp hm
      have up := inside m hs
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    calc
      _ = ∑ h ∈ D, F h := by
        unfold D
        rw [sum_image]
        intro m hm t ht e
        have a := (mem_filter.mp hm).2
        have b := (mem_filter.mp ht).2
        change m-n=t-n at e
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => nonneg h)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun n (_ : n∈S) => one n)

/-- Control all coordinates on the same good shifts at no extra factor
in the number of groups beyond the chosen deviation threshold. -/
theorem atypical {ι κ : Type*} (C B : Finset ι) (J : Finset κ)
    (err : ι → κ → ℝ) (t : ℝ) (pos : 0 ≤ t) (sub : B ⊆ C)
    (large : ∀ c∈B, ∃ j∈J, t ≤ |err c j|) :
    (B.card:ℝ)*t^2 ≤ ∑ c ∈ C, ∑ j ∈ J, (err c j)^2 := by
  have bound (c : ι) (hc : c∈B) : t^2 ≤ ∑ j ∈ J, (err c j)^2 := by
    obtain ⟨j,hj,big⟩ := large c hc
    have one : t^2 ≤ (err c j)^2 := by
      rw [←sq_abs (err c j)]
      exact pow_le_pow_left₀ pos big 2
    exact one.trans (single_le_sum (fun i _ => sq_nonneg (err c i)) hj)
  have first := sum_le_sum bound
  simp only [sum_const,nsmul_eq_mul] at first
  exact first.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun c _ _ => sum_nonneg (fun j _ => sq_nonneg (err c j))))

/-- Convert control of the uncentered pair moment and the exact mean
to the squared fluctuation around the measured stock size. -/
theorem centered {ι : Type*} (C : Finset ι) (X : ι → ℝ) (s e : ℝ)
    (mean : (∑ c ∈ C, X c) = (C.card:ℝ)*s)
    (pairs : (∑ c ∈ C, (X c)^2) ≤ (C.card:ℝ)*(s^2+e)) :
    (∑ c ∈ C, (X c-s)^2) ≤ (C.card:ℝ)*e := by
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [←sum_mul,←mul_sum,mean]
  nlinarith

end MomentsDecalages687
#print axioms MomentsDecalages687.differences
#print axioms MomentsDecalages687.atypical
#print axioms MomentsDecalages687.centered
