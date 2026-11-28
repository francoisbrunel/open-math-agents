import MoyenneCollisions687

namespace CoutTours687

/-- A logarithmic survival increment can be purchased at a cost bounded
by the probability lost, multiplied by the exponential of the mesh. -/
theorem step {a b C : ℝ} (order : a ≤ b) (mesh : Real.exp (b-a) ≤ C) :
    (b-a)*Real.exp (-a) ≤ C*(Real.exp (-a) - Real.exp (-b)) := by
  have h := Real.add_one_le_exp (b-a)
  have pos := Real.exp_pos (-a)
  have diff : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg order))
  have cancel : Real.exp (b-a) * Real.exp (-b) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp (b-a)-1)*Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (by linarith) pos.le
    _ = Real.exp (b-a)*(Real.exp (-a)-Real.exp (-b)) := by
      rw [mul_sub, cancel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mesh diff

/-- The bound telescopes, independently of the number of initial rounds. -/
theorem schedule (a : ℕ → ℝ) (C : ℝ) (order : Monotone a)
    (mesh : ∀ i, Real.exp (a (i+1)-a i) ≤ C) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a (i+1)-a i)*Real.exp (-a i) ≤
      C*(Real.exp (-a 0)-Real.exp (-a n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := step (order (Nat.le_succ n)) (mesh n)
    linarith

end CoutTours687

#print axioms CoutTours687.schedule
