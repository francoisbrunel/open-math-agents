import Mathlib.Tactic

namespace OccupationsBlocs687
open Finset

private theorem odd_sum (n : ℕ) : (∑ i ∈ range n, (2*i+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

/-- The maximal repeated-hit energy on all sampled grid periods can
be computed from the tail counts of their maximal occupancies. -/
theorem layers {α : Type*} (T : Finset α) (e : α → ℕ) (K : ℕ)
    (cap : ∀ h ∈ T, e h ≤ K) :
    (∑ h ∈ T, (e h)^2) =
      ∑ i ∈ range K, (2*i+1)*(T.filter fun h => i < e h).card := by
  classical
  symm
  calc
    _ = ∑ i ∈ range K, ∑ h ∈ T, if i < e h then 2*i+1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [Nat.mul_comm]
    _ = ∑ h ∈ T, ∑ i ∈ range K, if i < e h then 2*i+1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      rw [← sum_filter]
      have eqn : (range K).filter (fun i => i < e h) = range (e h) := by
        ext i
        simp only [mem_filter,mem_range]
        exact ⟨And.right, fun hi => ⟨hi.trans_le (cap h hh),hi⟩⟩
      rw [eqn,odd_sum]

/-- A squared-excess budget remains valid for any adaptively selected
subset of rows and for every window in which the caps hold. -/
theorem required_primes {ι α : Type*} [DecidableEq α] (P allRows : Finset ι)
    (S : Finset α) (row : ι → Finset α) (e : ι → ℕ) (allowed : P ⊆ allRows)
    (covered : S ⊆ P.biUnion row) (cap : ∀ p ∈ P, (row p).card ≤ 1+e p) :
    (S.card-P.card)^2 ≤ P.card * ∑ p ∈ allRows, (e p)^2 := by
  classical
  have count : S.card ≤ P.card + ∑ p ∈ P, e p := calc
    _ ≤ (P.biUnion row).card := card_le_card covered
    _ ≤ ∑ p ∈ P, (row p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (1+e p) := sum_le_sum cap
    _ = _ := by simp [sum_add_distrib]
  have sq := Nat.pow_le_pow_left (show S.card-P.card ≤ ∑ p ∈ P, e p by omega) 2
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) e
  calc
    _ ≤ _ := sq
    _ ≤ P.card * ∑ p ∈ P, (e p)^2 := by simpa using cs
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset allowed)

end OccupationsBlocs687
#print axioms OccupationsBlocs687.layers
#print axioms OccupationsBlocs687.required_primes
