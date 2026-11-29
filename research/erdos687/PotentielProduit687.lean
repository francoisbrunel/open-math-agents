import Mathlib.Tactic

namespace PotentielProduit687
open Finset

/-- A positive comparison function gives a diagonal lower bound on
one edge of the multiplicity form. The two differences of squares
cancel exactly, with no regularity assumptions on the coefficients. -/
theorem edge (a b u v : ℚ) (hu : 0<u) (hv : 0<v) :
    (1-v/u)*a^2+(1-u/v)*b^2 ≤ (a-b)^2 := by
  have eq : (a-b)^2-((1-v/u)*a^2+(1-u/v)*b^2) =
      u*v*(a/u-b/v)^2 := by field_simp [hu.ne',hv.ne']; ring
  have positive : 0 ≤ u*v*(a/u-b/v)^2 := by positivity
  linarith only [eq,positive]

theorem ground_state {ι : Type*} (E : Finset (ι × ι)) (c : ι × ι → ℚ)
    (f g : ι → ℚ) (pos : ∀ e ∈ E, 0≤c e)
    (test : ∀ e ∈ E, 0<g e.1 ∧ 0<g e.2) :
    (∑ e ∈ E, c e*((1-g e.2/g e.1)*(f e.1)^2+
        (1-g e.1/g e.2)*(f e.2)^2)) ≤
      ∑ e ∈ E, c e*(f e.1-f e.2)^2 := by
  exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left
    (edge _ _ _ _ (test e he).1 (test e he).2) (pos e he)

/-- Insertion and deletion ratios of the multiplicative comparison
weight, with t the scaled logarithm of the prime. -/
theorem ratios (g t : ℚ) (hg : 0 < g) (ht : 0 ≤ t) :
    1-(g/(1+t))/g=t/(1+t) ∧ 1-(g*(1+t))/g= -t := by
  have h1 : 0<1+t := by linarith
  constructor <;> field_simp [hg.ne',h1.ne'] <;> ring

end PotentielProduit687
#print axioms PotentielProduit687.ground_state
#print axioms PotentielProduit687.ratios
