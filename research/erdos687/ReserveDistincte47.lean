import Mathlib.Data.Fintype.Basic

namespace ReserveDistincte47

/-- Count positions in [1,H] after assigning the three free classes
and prescribing residue zero at the remaining primes through 17. -/
def count (H : ℕ) (a : Fin 2) (b : Fin 3) (c : Fin 5) : ℕ :=
  ((List.range H).filter fun i =>
    let n := i+1
    n%2 != a.val && n%3 != b.val && n%5 != c.val &&
    n%7 != 0 && n%11 != 0 && n%13 != 0 && n%17 != 0).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem threshold :
    count 61 1 0 0 = 8 ∧
    ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5, 9 ≤ count 62 a b c := by
  decide

end ReserveDistincte47
#print axioms ReserveDistincte47.threshold
