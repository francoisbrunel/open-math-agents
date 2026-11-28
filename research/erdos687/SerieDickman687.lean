import FacteursDickman687
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace SerieDickman687
open PowerSeries Finset FacteursDickman687
open scoped PowerSeries BigOperators

noncomputable def series (n : ℕ) : PowerSeries ℝ := ∏ i ∈ range n, factor i
noncomputable def row (n k : ℕ) : ℝ := coeff k (series n)

theorem mass (n : ℕ) : HasSum (row n) (Real.exp (harmonic n:ℝ)) := by
  induction n with
  | zero =>
    have eq : row 0 = fun k : ℕ => if k=0 then (1:ℝ) else 0 := by
      funext k
      simp only [row,series,range_zero,prod_empty,PowerSeries.coeff_one]
    rw [eq]
    simpa only [harmonic_zero,Rat.cast_zero,Real.exp_zero] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  | succ n ih =>
    have next := FacteursDickman687.mass n
    have h := hasSum_sum_range_mul_of_summable_norm ih.summable.norm next.summable.norm
    rw [ih.tsum_eq,next.tsum_eq,← Real.exp_add] at h
    have expand (k : ℕ) : row (n+1) k =
        ∑ j ∈ range (k+1), row n j * coeff (k-j) (factor n) := by
      simp only [row,series,prod_range_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change HasSum (fun k => row (n+1) k) _
    simp_rw [expand]
    simpa only [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one,Rat.cast_one,one_div] using h

theorem derivative (n : ℕ) :
    PowerSeries.derivative (series n) = (∑ j ∈ range n, X^j)*series n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [show series (n+1)=series n*factor n by simp [series,prod_range_succ],
      Derivation.leibniz,ih,FacteursDickman687.deriv,sum_range_succ]
    simp only [smul_eq_mul]
    ring

theorem recurrence (n k : ℕ) :
    ((k:ℝ)+1)*row n (k+1) = ∑ j ∈ range n, if j ≤ k then row n (k-j) else 0 := by
  have h := congrArg (coeff k) (derivative n)
  simpa only [coeff_derivative,Finset.sum_mul,map_sum,coeff_X_pow_mul',row,mul_comm] using h

theorem zero (n : ℕ) : row n 0 = 1 := by
  induction n with
  | zero => simp [row,series]
  | succ n ih =>
    have single := factor_zero n
    simp only [row,series,prod_range_succ,coeff_zero_eq_constantCoeff,map_mul] at ih ⊢
    rw [← coeff_zero_eq_constantCoeff,single,mul_one]
    simpa only [coeff_zero_eq_constantCoeff] using ih

theorem initial (n k : ℕ) (hk : k ≤ n) : row n k = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact zero n
    | succ k =>
      have hsum := recurrence n k
      have subs : range (k+1) ⊆ range n := range_subset_range.mpr hk
      rw [← Finset.sum_subset subs (fun j _ hj => if_neg (by simp at hj; omega))] at hsum
      have eq (j : ℕ) (hj : j ∈ range (k+1)) :
          (if j ≤ k then row n (k-j) else 0) = 1 := by
        have h := mem_range.mp hj
        rw [if_pos (by omega),ih (k-j) (by omega) (by omega)]
      rw [sum_congr rfl eq] at hsum
      simp at hsum
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem window (n p : ℕ) (hn : 0 < n) :
    ((p+n:ℕ):ℝ)*row n (p+n) = ∑ i ∈ range n, row n (p+i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := recurrence (m+1) (p+m)
  rw [← sum_range_reflect (fun i => row (m+1) (p+i)) (m+1)]
  convert h using 1
  · push_cast
    rw [Nat.add_assoc]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [if_pos (by omega)]
    congr 1
    omega

end SerieDickman687

#print axioms SerieDickman687.mass
#print axioms SerieDickman687.window
