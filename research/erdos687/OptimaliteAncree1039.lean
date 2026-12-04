import BrancheGauche1039
import BrancheDroite1039
import Plein1583_6315
import Mathlib.Data.Nat.ModEq

namespace OptimaliteAncree1039

def Fixed (a : ℕ → ℕ) := ∀ p ≤ 1039, p.Prime → a p % p = BordsBinaires1039.anchor % p
def Hit (a : ℕ → ℕ) (n : ℕ) := ∃ p ≤ 1583, p.Prime ∧ n % p = a p % p

/-- Exact initial interval lengths when the small-prime residues of the witness are fixed. -/
theorem lengths (H : ℕ) :
    (∃ a, Fixed a ∧ ∀ n, 1 ≤ n → n ≤ H → Hit a n) ↔ H ≤ 6315 := by
  constructor
  · rintro ⟨a, pinned, cover⟩
    by_contra! h
    exact BrancheDroite1039.obstruction a pinned (fun n lo hi => cover n lo (by omega))
  · intro h
    refine ⟨fun _ => BordsBinaires1039.anchor, fun _ _ _ => rfl, ?_⟩
    intro n lo hi
    obtain ⟨d, hd, hx, e⟩ := Plein1583_6315.At250.full_slice n lo (by omega)
    obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    exact ⟨p, (Nat.le_of_dvd (by omega) dvd).trans hx, prime, Nat.ModEq.of_dvd dvd e⟩

/-- Every completion attaining this length misses both adjacent sites. -/
theorem endpoints (a : ℕ → ℕ) (pinned : Fixed a)
    (cover : ∀ n, 1 ≤ n → n ≤ 6315 → Hit a n) : ¬Hit a 0 ∧ ¬Hit a 6316 := by
  constructor
  · intro zero
    apply BrancheGauche1039.obstruction a pinned
    intro n _ hi
    change Hit a n
    by_cases h : n = 0
    · simpa only [h] using zero
    · exact cover n (by omega) hi
  · intro last
    apply BrancheDroite1039.obstruction a pinned
    intro n lo hi
    change Hit a n
    by_cases h : n = 6316
    · simpa only [h] using last
    · exact cover n lo (by omega)

end OptimaliteAncree1039
#print axioms OptimaliteAncree1039.lengths
#print axioms OptimaliteAncree1039.endpoints
