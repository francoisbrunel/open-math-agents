import Mathlib.Tactic

namespace DensitePaire687

/-- In the label variable the two primality exclusions and the early
neighbor exclusion are distinct whenever the first endpoint survives. -/
theorem three_classes {K : Type*} [Field K] {q m a h : K}
    (q0 : q ≠ 0) (m0 : m ≠ 0) (a0 : a ≠ 0) (h0 : h ≠ 0)
    (survives : m*q ≠ a) :
    -q/h ≠ 0 ∧ (a/m-q)/h ≠ 0 ∧ (a/m-q)/h ≠ -q/h := by
  refine ⟨div_ne_zero (neg_ne_zero.mpr q0) h0,?_,?_⟩
  · apply div_ne_zero _ h0
    apply sub_ne_zero.mpr
    exact fun eq => survives (by rw [div_eq_iff m0] at eq; rw [eq,mul_comm])
  · intro eq
    have same := (div_left_inj' h0).mp eq
    have vanished : a/m=0 := by linear_combination same
    exact div_ne_zero a0 m0 vanished

noncomputable def tail (t : ℝ) :=
  ((t-3)*(t-2)*(t-1)*t)/((t+1)*(t+2)*(t+3)*(t+4))

/-- A telescoping uniform lower bound for the two-point local product. -/
theorem local_factor (r : ℝ) (hr : 5 ≤ r) :
    (1-16/r^2)*(1-1/(r-1))^2 ≤ 1-2/(r-2) := by
  have one : 0<r-1 := by linarith
  have two : 0<r-2 := by linarith
  have pos : 0<r := by linarith
  field_simp
  nlinarith only [show 0 ≤ (r-5)^3 by positivity,
    show 0 ≤ (r-5)^2 by positivity, show 0 ≤ r-5 by linarith]

theorem telescope (t : ℝ) (ht : 4 ≤ t) :
    tail t = (1-16/(t+1)^2)*tail (t+1) := by
  dsimp [tail]
  field_simp
  ring

theorem tail_le_one (t : ℝ) (ht : 4 ≤ t) : tail t ≤ 1 := by
  dsimp [tail]
  apply (div_le_one (by positivity : 0<(t+1)*(t+2)*(t+3)*(t+4))).mpr
  nlinarith only [show 0≤t^3 by positivity, sq_nonneg t, show 0≤t by linarith]

theorem product_floor (k : ℕ) :
    1/70 ≤ ∏ j ∈ Finset.range k, (1 - 16/((j:ℝ)+5)^2) := by
  have identity (n : ℕ) :
      (∏ j ∈ Finset.range n, (1-16/((j:ℝ)+5)^2)) * tail (n+4) = 1/70 := by
    induction n with
    | zero => norm_num [tail]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      push_cast
      have step := telescope ((n:ℝ)+4) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [step] at ih
      convert ih using 1
      ring_nf
  rw [← identity k]
  have positive : 0 ≤ ∏ j ∈ Finset.range k, (1-16/((j:ℝ)+5)^2) := by
    apply Finset.prod_nonneg
    intro j _
    have lower : 16 ≤ ((j:ℝ)+5)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr lower)
  exact (mul_le_mul_of_nonneg_left (tail_le_one ((k:ℝ)+4)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])) positive).trans_eq (mul_one _)

theorem sparse_density (k : ℕ) (active : Finset ℕ) :
    1/70 ≤ ∏ j ∈ Finset.range k, if j+5 ∈ active then
      (1-2/((j:ℝ)+5-2))/(1-1/((j:ℝ)+5-1))^2 else 1 := by
  apply (product_floor k).trans
  apply Finset.prod_le_prod₀
  · intro j _
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  · intro j _
    split_ifs
    · have h : 0 < 1-1/((j:ℝ)+5-1) := by
        apply sub_pos.mpr
        exact (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) j])).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact (le_div_iff₀ (sq_pos_of_pos h)).mpr
        (local_factor ((j:ℝ)+5) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    · exact sub_le_self _ (by positivity)

end DensitePaire687
#print axioms DensitePaire687.three_classes
#print axioms DensitePaire687.local_factor
#print axioms DensitePaire687.product_floor
#print axioms DensitePaire687.sparse_density
