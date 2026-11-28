import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Choosing a partial sieve that maximizes its normalized survivor
count makes the comparison with a product hold for all further batches.
The survival factors need not be equal or come from a probability law. -/
namespace NoyauCouverture687
open Finset

theorem batch_core {P : Type*} [DecidableEq P] (primes : Finset P)
    (stock : Finset P → ℝ) (survival : P → ℝ)
    (pos : ∀ p ∈ primes, 0 < survival p)
    (initial : 0 < stock ∅) (covered : stock primes = 0) :
    ∃ a ⊆ primes, a ≠ primes ∧
      stock ∅ * (∏ p ∈ a, survival p) ≤ stock a ∧
      ∀ t ⊆ primes, Disjoint a t →
        stock (a ∪ t) ≤ stock a * (∏ p ∈ t, survival p) := by
  let weight (s : Finset P) := ∏ p ∈ s, survival p
  have wp (s : Finset P) (hs : s ⊆ primes) : 0 < weight s :=
    prod_pos fun p hp => pos p (hs hp)
  have mem0 : (∅ : Finset P) ∈ primes.powerset := by simp
  obtain ⟨a,ha,hm⟩ := exists_max_image primes.powerset
    (fun s => stock s / weight s) ⟨∅,mem0⟩
  have sub := mem_powerset.mp ha
  have base := hm ∅ mem0
  simp only [weight,prod_empty,div_one] at base
  have lower := (le_div_iff₀ (wp a sub)).mp base
  have alive : 0 < stock a := (mul_pos initial (wp a sub)).trans_le lower
  refine ⟨a,sub,?_,lower,?_⟩
  · intro h
    simpa [h,covered] using alive
  · intro t ht hd
    have both : a ∪ t ⊆ primes := union_subset sub ht
    have cmp := (div_le_div_iff₀ (wp _ both) (wp a sub)).mp
      (hm _ (mem_powerset.mpr both))
    have split : weight (a ∪ t) = weight a * weight t := prod_union hd
    rw [split] at cmp
    apply (mul_le_mul_iff_left₀ (wp a sub)).mp
    simpa [weight,mul_left_comm,mul_comm,mul_assoc] using cmp

end NoyauCouverture687
#print axioms NoyauCouverture687.batch_core
