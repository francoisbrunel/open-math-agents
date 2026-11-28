import Mathlib.Tactic

namespace RobustesseTroisDemi687

/-- The pointwise two- and three-term Bonferroni polynomials for an
integer incidence multiplicity, with factorial denominators cleared. -/
theorem bonferroni (n : ℕ) :
    6-6*(n:ℤ)+3*n*(n-1:ℤ)-(n:ℤ)*(n-1:ℤ)*(n-2:ℤ) ≤
      6*(if n=0 then (1:ℤ) else 0) ∧
    2*(if n=0 then (1:ℤ) else 0) ≤ 2-2*(n:ℤ)+(n:ℤ)*(n-1:ℤ) := by
  by_cases h : n ≤ 3
  · interval_cases n <;> decide
  · have hn : 4 ≤ (n:ℤ) := by exact_mod_cast (show 4 ≤ n by omega)
    simp only [if_neg (show n≠0 by omega),mul_zero]
    have h1 : 0 ≤ ((n:ℤ)-1)*((n:ℤ)-2) := mul_nonneg (by omega) (by omega)
    have h2 := mul_nonneg h1 (show 0 ≤ (n:ℤ)-3 by omega)
    constructor <;> nlinarith

noncomputable def P₂ (s : ℝ) := 1-s+s^2/2
noncomputable def P₃ (s : ℝ) := P₂ s-s^3/6

/-- Combine the cubic estimate on the original stock and the quadratic
estimate on every additional large row, allowing arbitrary overlaps. -/
theorem survivor_count {α : Type*} (S : Finset α) (small large : α → ℕ) :
    ∑ v ∈ S, (let n : ℤ := small v
      6-6*n+3*n*(n-1)-n*(n-1)*(n-2)-3*(large v : ℤ)*(2-2*n+n*(n-1))) ≤
      6*(((S.filter fun v => small v=0 ∧ large v=0).card : ℕ) : ℤ) := by
  classical
  have point (v : α) :
      (let n : ℤ := small v
       6-6*n+3*n*(n-1)-n*(n-1)*(n-2)-3*(large v : ℤ)*(2-2*n+n*(n-1))) ≤
      6*(if small v=0 ∧ large v=0 then (1:ℤ) else 0) := by
    obtain ⟨lo,hi⟩ := bonferroni (small v)
    have mul := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3*(large v:ℤ) by positivity)
    apply (sub_le_sub lo mul).trans
    by_cases h : small v=0
    · by_cases g : large v=0
      · simp [h,g]
      · have lb : (1:ℤ) ≤ (large v:ℤ) := by exact_mod_cast (show 1 ≤ large v by omega)
        simp [h,g]
        linarith
    · simp [h]
  calc
    _ ≤ ∑ v ∈ S, 6*(if small v=0 ∧ large v=0 then (1:ℤ) else 0) :=
      Finset.sum_le_sum (fun v _ => point v)
    _ = _ := by rw [← Finset.mul_sum]; congr 1; simp

/-- The surviving fraction after arbitrary small and large changes.
On the large rows the two-term upper polynomial accounts for points
already removed on small rows. -/
theorem margin {s u : ℝ} (hs : 0 ≤ s) (large : u ≤ 7/10)
    (budget : s+u ≤ 3/2) :
    1/16 ≤ P₃ s - u*P₂ s := by
  have pos : 1/2 ≤ P₂ s := by unfold P₂; nlinarith [sq_nonneg (s-1)]
  have nonneg : 0 ≤ P₂ s := by linarith
  by_cases small : s ≤ 4/5
  · have cube := pow_le_pow_left₀ hs small 3
    have prod := mul_le_mul_of_nonneg_right large nonneg
    unfold P₃
    nlinarith
  · have prod := mul_le_mul_of_nonneg_right (show u ≤ 3/2-s by linarith) nonneg
    have sign := mul_nonneg (sq_nonneg (s-3/2)) (show 0 ≤ s-3/4 by linarith)
    unfold P₃ P₂ at *
    nlinarith

end RobustesseTroisDemi687
#print axioms RobustesseTroisDemi687.bonferroni
#print axioms RobustesseTroisDemi687.survivor_count
#print axioms RobustesseTroisDemi687.margin
