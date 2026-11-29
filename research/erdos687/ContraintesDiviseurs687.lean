import Mathlib.Tactic

namespace ContraintesDiviseurs687

/-- A stationary law with exact low divisor moments and bounded high
moments obeys all interval floor/ceiling tests, including simultaneous
tests on any shorter subinterval. -/
theorem every_length {h H D d : ℕ} (hd : 0<d) (hH : h≤H) (HD : H≤D)
    (m : ℚ) (pos : 0≤m) (small : d≤D → m=1/(d:ℚ))
    (large : D<d → (H:ℚ)*m≤1) :
    (⌊(h:ℚ)/d⌋:ℚ) ≤ h*m ∧ h*m ≤ (⌈(h:ℚ)/d⌉:ℚ) := by
  by_cases test : d≤D
  · rw [small test, mul_one_div]
    exact ⟨Int.floor_le _,Int.le_ceil _⟩
  · have far : h<d := by omega
    have ratio : (h:ℚ)/d < 1 := (div_lt_one (by exact_mod_cast hd)).mpr (by exact_mod_cast far)
    have low : ⌊(h:ℚ)/d⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity,ratio⟩
    rw [low,Int.cast_zero]
    refine ⟨by positivity,?_⟩
    by_cases zero : h=0
    · simp [zero]
    have strict : (0:ℚ)<h := by exact_mod_cast Nat.pos_of_ne_zero zero
    have c : 0<⌈(h:ℚ)/d⌉ := Int.ceil_pos.mpr (by positivity)
    have unit : (1:ℚ) ≤ (⌈(h:ℚ)/d⌉:ℚ) := by exact_mod_cast (by omega : (1:ℤ)≤⌈(h:ℚ)/d⌉)
    exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast hH : (h:ℚ)≤H) pos).trans
      (large (by omega))).trans unit

private def ps : Finset ℕ := {2,3,5,7}
private def mask (n : ℕ) := ps.filter fun p => n%p=0 ∨ (n=1 ∧ p=7)

/-- All ten sites have an owner, and every whole-interval squarefree
intersection passes its exact integer rounding constraints. -/
theorem ten_masks :
    (∀ n ∈ Finset.Icc 1 10, (mask n).Nonempty) ∧
    ∀ T ∈ ps.powerset,
      let d := ∏ p ∈ T, p
      let N := ((Finset.Icc 1 10).filter fun n => T ⊆ mask n).card
      10/d ≤ N ∧ N ≤ (10+d-1)/d := by decide +kernel

/-- The true congruence problem on the same ten sites is infeasible. -/
theorem no_ten : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5, ∀ d : Fin 7,
    ∃ n : Fin 10, (n.val+1)%2 ≠ a.val ∧ (n.val+1)%3 ≠ b.val ∧
      (n.val+1)%5 ≠ c.val ∧ (n.val+1)%7 ≠ d.val := by decide +kernel

end ContraintesDiviseurs687
#print axioms ContraintesDiviseurs687.every_length
#print axioms ContraintesDiviseurs687.ten_masks
#print axioms ContraintesDiviseurs687.no_ten
