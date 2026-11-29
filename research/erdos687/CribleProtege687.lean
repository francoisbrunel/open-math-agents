import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace CribleProtege687
open Finset

/-- Losing a small zero row cannot expose a nonsmooth number unless it
also loses a zero row in the longer interval of prime moduli. -/
theorem smooth_after_loss {p m w z b : ℕ} (prime : p.Prime) (wp : w < p)
    (pz : p ≤ z) (pos : 0 < m) (short : m ≤ w*b) (div : p ∣ m)
    (no_mid : ∀ q, q.Prime → z < q → q ≤ b → ¬ q ∣ m) :
    ∀ q, q.Prime → q ∣ m → q ≤ z := by
  intro q hq dq
  by_contra! high
  have qb : b < q := lt_of_not_ge (fun le => no_mid q hq high le dq)
  have co := (Nat.coprime_primes prime hq).mpr (by omega : p ≠ q)
  have bound := Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd div dq)
  nlinarith only [bound,short,Nat.mul_lt_mul_of_pos_right wp hq.pos,
    Nat.mul_le_mul_left w qb.le]

/-- Double-count all the erased high rows, counting a site at most
its row capacity each time. No independence assumptions are needed. -/
theorem loss_sum (T P : Finset ℕ) (erased : ℕ → ℕ → Prop)
    [DecidableRel erased] (c : ℕ → ℕ) :
    (∑ t ∈ T, ∑ p ∈ P, if erased t p then c p else 0) =
      ∑ p ∈ P, (T.filter fun t => erased t p).card * c p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter]
  simp

end CribleProtege687

#print axioms CribleProtege687.smooth_after_loss
#print axioms CribleProtege687.loss_sum
