import PopulationApresCrible687

open scoped BigOperators

namespace MoyenneCollisions687

/-- A block pair can be padded with zero slots. This estimate replaces its
exponential collision loss by a sum of single-pair losses, with the number
of slots entering the exponent. -/
theorem sum_excess {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.card : ℝ) * (Real.exp (∑ i ∈ s, f i) - 1) ≤
      ∑ i ∈ s, (Real.exp ((s.card : ℝ) * f i) - 1) := by
  let total := ∑ i ∈ s, f i
  have tangent (i : ι) :
      Real.exp total * ((s.card : ℝ) * f i - total + 1) ≤
        Real.exp ((s.card : ℝ) * f i) := by
    calc
      _ ≤ Real.exp total * Real.exp ((s.card : ℝ) * f i - total) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h := Finset.sum_le_sum (fun i (_ : i ∈ s) => tangent i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  change Real.exp total * ((s.card : ℝ) * total - (s.card : ℝ) * total +
    (s.card : ℝ) * 1) ≤ _ at h
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (s.card : ℝ) * (Real.exp total - 1) ≤ _
  linarith

/-- Removing the empty product leaves precisely the nonempty divisors
in the squarefree expansion of the exponential collision kernel. -/
theorem kernel_expansion {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    Real.exp (∑ i ∈ s, f i) - 1 =
      ∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, (Real.exp (f i) - 1) := by
  have full := Finset.prod_add_one (f := fun i => Real.exp (f i) - 1) s
  simp only [sub_add_cancel] at full
  rw [Real.exp_sum, full]
  have empty : (∅ : Finset ι) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset s)
  have split := Finset.sum_erase_add
    (f := fun t : Finset ι => ∏ i ∈ t, (Real.exp (f i) - 1)) _ empty
  simp only [Finset.prod_empty] at split
  linarith

/-- Reserving mass below one turns the expected overflow estimate into
a variance bound with no square root loss. -/
theorem excess_with_slack {s μ ε : ℝ} (ep : 0 ≤ ε) (reserve : μ ≤ 1-ε) :
    4*ε*max (s-1) 0 ≤ (s-μ)^2 := by
  rcases le_total s 1 with h | h
  · rw [max_eq_right (by linarith : s-1 ≤ 0),mul_zero]
    exact sq_nonneg _
  · rw [max_eq_left (by linarith : 0 ≤ s-1)]
    nlinarith only [sq_nonneg (s-μ-2*ε),
      mul_nonneg ep (show 0 ≤ 1-ε-μ by linarith)]

end MoyenneCollisions687

#print axioms MoyenneCollisions687.sum_excess
#print axioms MoyenneCollisions687.kernel_expansion
#print axioms MoyenneCollisions687.excess_with_slack
