import QuatreCouvrants687

namespace BudgetQuatre687
open Finset

/-- Sum a projected deficit only once, even when a different
subcollection of child cells is selected for each parent. -/
theorem projection {κ ι : Type*} (parents : Finset κ) (all : Finset ι)
    (selected : κ → Finset ι) (sub : ∀ k ∈ parents, selected k ⊆ all)
    (gap : κ → ι → ℝ) (allowance : κ → ℝ) {budget : ℝ}
    (positive : ∀ k ∈ parents, ∀ i ∈ all, 0 ≤ gap k i)
    (marginal : ∀ k ∈ parents, ∑ i ∈ all, gap k i ≤ allowance k)
    (total : ∑ k ∈ parents, allowance k ≤ budget) :
    (∑ k ∈ parents, ∑ i ∈ selected k, gap k i) ≤ budget := by
  apply le_trans _ total
  apply sum_le_sum
  intro k hk
  exact (sum_le_sum_of_subset_of_nonneg (sub k hk)
    (fun i hi _ => positive k hk i hi)).trans (marginal k hk)

/-- A measured positive surplus forces uncovered mass or a lower
bound on the mass of distinct sites in the four-hit event. -/
theorem alternative {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (a b : ι → ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) (gap holes : ℝ)
    (hg : 0 ≤ gap)
    (supply : gap ≤ 2*holes + ∑ i ∈ S, w i*((a i : ℝ)*b i-a i)) :
    let E := S.filter (fun i => 0 < a i ∧ 2 ≤ b i)
    gap/4 ≤ holes ∨ (gap/2)^4 ≤
      ((∑ i ∈ E, w i*(a i : ℝ)^4) * ∑ i ∈ E, w i) *
        (∑ i ∈ E, w i*(b i : ℝ)^2)^2 := by
  dsimp only
  by_cases many : gap/4 ≤ holes
  · exact Or.inl many
  right
  let E := S.filter (fun i => 0 < a i ∧ 2 ≤ b i)
  have onE (i : ι) (hi : i ∈ E) : 0 ≤ w i :=
    hw i (mem_filter.mp hi).1
  have located := QuatreCouvrants687.excess S w hw a b
  change _ ≤ ∑ i ∈ E, w i*((a i : ℝ)*b i) at located
  have lower : gap/2 ≤ ∑ i ∈ E, w i*((a i : ℝ)*b i) := by linarith
  have fourth := pow_le_pow_left₀ (by linarith : 0 ≤ gap/2) lower 4
  simp_rw [← mul_assoc] at fourth
  exact fourth.trans (QuatreCouvrants687.distinct_mass E w
    (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) onE)

end BudgetQuatre687
#print axioms BudgetQuatre687.projection
#print axioms BudgetQuatre687.alternative
