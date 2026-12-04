import DoublesSemipremiers687
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SondesSousSeuil687
open Finset

/-- An aligned terminal prime cannot hit the product of two smaller primes. -/
theorem no_aligned {p q z ell : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : ell.Prime) (ps : p≤z) (qs : q≤z) (large : z<ell) : ¬ell ∣ p*q := by
  intro hit
  rcases (DoublesSemipremiers687.owners hp hq he).mp hit with rfl | rfl <;> omega

/-- Single-shift transfer on actual distinct sites. Empty aligned rows
have cost zero. After multiplying by a common denominator the sieve
budgets can all be expressed as integers. -/
theorem fraction (before after primes : Finset ℕ) (rows : ℕ → Finset ℕ)
    (budget : ℕ → ℕ) (L : ℕ)
    (cover : after ⊆ primes.biUnion rows)
    (caps : ∀ p∈primes, (rows p).card ≤ budget p)
    (estimate : L*(∑ p ∈ primes, budget p) ≤ before.card) :
    L*after.card ≤ before.card := by
  exact (Nat.mul_le_mul_left _ (((card_le_card cover).trans card_biUnion_le).trans
    (sum_le_sum caps))).trans estimate

end SondesSousSeuil687
#print axioms SondesSousSeuil687.no_aligned
#print axioms SondesSousSeuil687.fraction
