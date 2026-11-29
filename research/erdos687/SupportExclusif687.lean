import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

namespace SupportExclusif687
open Finset

/-- If the small prime divisors of each offset are exactly the primes
whose rows moved off the anchor, every offset needs its own larger
prime, with normalized residue equal to that offset. -/
theorem distinct_late_rows {x z : ℕ} (a : ℕ → ℕ) (S D : Finset ℕ)
    (early : ∀ p ∈ z.primesLE, p ∈ S ↔ a p % p ≠ 0)
    (support : ∀ d ∈ D, d.primeFactors = S)
    (window : ∀ d ∈ D, 1 < d ∧ d ≤ z)
    (cover : ∀ d ∈ D, ∃ p ∈ x.primesLE, d % p = a p % p) :
    D.card ≤ ((x.primesLE \ z.primesLE).filter fun p => 1 < a p % p).card := by
  let E := (x.primesLE \ z.primesLE).filter fun p => 1 < a p % p
  have sub : D ⊆ E.image (fun p => a p % p) := by
    intro d hd
    obtain ⟨p,hp,hit⟩ := cover d hd
    have prime := (Nat.mem_primesLE.mp hp).2
    obtain ⟨lo,hi⟩ := window d hd
    have late : z < p := by
      by_contra! bound
      have small := Nat.mem_primesLE.mpr ⟨bound,prime⟩
      have iff' : p ∈ S ↔ d % p = 0 := by
        rw [← support d hd,Nat.mem_primeFactors]
        simp [prime,show d ≠ 0 by omega,Nat.dvd_iff_mod_eq_zero]
      have moved := early p small
      by_cases inS : p ∈ S
      · exact (moved.mp inS) (hit.symm.trans (iff'.mp inS))
      · have zero : a p % p = 0 := by by_contra nz; exact inS (moved.mpr nz)
        exact inS (iff'.mpr (hit.trans zero))
    have eq : a p % p = d := by simpa [Nat.mod_eq_of_lt (hi.trans_lt late)] using hit.symm
    have out : p ∉ z.primesLE := fun h => late.not_ge (Nat.mem_primesLE.mp h).1
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,out⟩,by omega⟩,eq⟩
  exact (card_le_card sub).trans card_image_le

end SupportExclusif687
#print axioms SupportExclusif687.distinct_late_rows
