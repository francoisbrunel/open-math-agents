import MargesPaires687

namespace MotifsDiviseurs687
open Finset MargesPaires687

/-- A full binary pattern prescribes hits and misses, with any other
coordinates free. -/
def pattern (P I O : Finset ℕ) (m : Finset ℕ → ℚ) :=
  ∑ A ∈ P.powerset, if I⊆A ∧ Disjoint A O then m A else 0

theorem split (P I O : Finset ℕ) (p : ℕ) (m : Finset ℕ → ℚ) :
    pattern P I (insert p O) m + pattern P (insert p I) O m = pattern P I O m := by
  unfold pattern
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  by_cases present : p∈A <;> by_cases include' : I⊆A <;> by_cases apart : Disjoint A O <;>
    simp [Finset.disjoint_insert_right,insert_subset_iff,present,include',apart]

/-- Equality of the inclusion moments on a divisor and all its
subdivisors forces equality for every exact mask on that divisor. -/
theorem determined (P D : Finset ℕ) (m b : Finset ℕ → ℚ)
    (eqn : ∀ T ⊆ D, moment P T m=moment P T b) (I O : Finset ℕ)
    (inside : I⊆D) (outside : O⊆D) : pattern P I O m=pattern P I O b := by
  classical
  induction O using Finset.induction_on generalizing I with
  | empty =>
    simpa [pattern,moment,sum_filter] using eqn I inside
  | @insert p O hp ih =>
    have previous := ih I inside (subset_insert p O |>.trans outside)
    have ip : insert p I ⊆ D := insert_subset (outside (mem_insert_self p O)) inside
    have marked := ih (insert p I) ip (subset_insert p O |>.trans outside)
    linarith only [split P I O p m,split P I O p b,previous,marked]

end MotifsDiviseurs687
#print axioms MotifsDiviseurs687.determined
