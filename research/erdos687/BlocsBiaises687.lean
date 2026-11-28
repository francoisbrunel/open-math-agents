import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conditional avoidance and the full-fiber cost of capped block sampling. -/
namespace BlocsBiaises687
open Finset

/-- At each coordinate the forbidden residues of the block and of the new
vertex are disjoint. Their masses may vary freely between coordinates. -/
theorem disjoint_avoidance {ι : Type*} (P : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (hb : ∀ i ∈ P, 0 ≤ b i)
    (total : ∀ i ∈ P, a i + b i ≤ 1) :
    (∏ i ∈ P, (1-a i-b i)) ≤ (∏ i ∈ P, (1-a i)) * (∏ i ∈ P, (1-b i)) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith only [total i hi])
    (fun i hi => by nlinarith only [mul_nonneg (ha i hi) (hb i hi)])

/-- Sum all vertices that the chosen residue hits, including those outside
its selected label. The conditional probabilities in the fiber are bounded
by one on the label and by q elsewhere. -/
theorem full_fiber_cost {ι κ : Type*} [DecidableEq ι] (P : Finset κ)
    (E F : κ → Finset ι) (prob : κ → ι → ℝ) {q M : ℝ} (hq : 0 ≤ q)
    (inside : ∀ p ∈ P, E p ⊆ F p) (cap : ∀ p ∈ P, ((F p).card:ℝ) ≤ M)
    (onLabel : ∀ p ∈ P, ∀ i ∈ E p, prob p i ≤ 1)
    (offLabel : ∀ p ∈ P, ∀ i ∈ F p, i ∉ E p → prob p i ≤ q) :
    (∑ p ∈ P, ∑ i ∈ F p, prob p i) ≤
      (∑ p ∈ P, ((E p).card:ℝ)) + (P.card:ℝ)*(q*M) := by
  classical
  have one (p : κ) (hp : p ∈ P) :
      (∑ i ∈ F p, prob p i) ≤ ((E p).card:ℝ)+q*M := by
    have label : (∑ i ∈ E p, prob p i) ≤ ((E p).card:ℝ) := by
      simpa using Finset.sum_le_sum (onLabel p hp)
    have outside : (∑ i ∈ F p \ E p, prob p i) ≤ ((F p \ E p).card:ℝ)*q := by
      simpa using (Finset.sum_le_sum (s := F p \ E p) (fun i hi =>
        offLabel p hp i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2))
    have card : ((F p \ E p).card:ℝ) ≤ M :=
      (show ((F p \ E p).card:ℝ) ≤ ((F p).card:ℝ) by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : F p \ E p ⊆ F p)).trans (cap p hp)
    have split := Finset.sum_sdiff (f := prob p) (inside p hp)
    linarith only [label,outside,split,mul_le_mul_of_nonneg_right card hq]
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum one

end BlocsBiaises687
#print axioms BlocsBiaises687.disjoint_avoidance
#print axioms BlocsBiaises687.full_fiber_cost
