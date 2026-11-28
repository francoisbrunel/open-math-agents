import InverseNatif687

namespace ReparationAmincie687
open Finset

def missed (P D : Finset ℕ) (a : ℕ → ℕ) (H : ℕ) :=
  (Icc 1 H).filter fun n => ∀ p ∈ P \ D, n%p ≠ a p%p

/-- After removing any chosen rows, one distinct released prime per
remaining hole suffices to cover the entire interval. -/
theorem repair (x H : ℕ) (D : Finset ℕ) (a : ℕ → ℕ) (sub : D ⊆ x.primesLE)
    (enough : (missed x.primesLE D a H).card ≤ D.card) : H ≤ Erdos687.Y x := by
  obtain ⟨r,fill⟩ := Extension687.completes_of_card enough
  apply Transfert687.le_Y_of_covered
  refine ⟨fun p => if p ∈ D then r p else a p,?_⟩
  intro n hn
  by_cases h : n ∈ missed x.primesLE D a H
  · obtain ⟨p,hp,hit⟩ := fill n h
    obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp (sub hp)
    exact ⟨p,px,pr,by simpa [hp,Nat.ModEq] using hit⟩
  · have witness : ∃ p ∈ x.primesLE \ D, n%p = a p%p := by
      by_contra! none
      exact h (mem_filter.mpr ⟨hn,none⟩)
    obtain ⟨p,hp,hit⟩ := witness
    obtain ⟨prime,out⟩ := mem_sdiff.mp hp
    obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp prime
    exact ⟨p,px,pr,by simpa [out,Nat.ModEq] using hit⟩

/-- Beyond the true maximum, the reserve of released primes is too
small for every mask. This applies to any finite distribution on masks. -/
theorem expectation (x H : ℕ) (beyond : Erdos687.Y x < H) (a : ℕ → ℕ)
    (masks : Finset (Finset ℕ)) (sub : ∀ D ∈ masks, D ⊆ x.primesLE)
    (w : Finset ℕ → ℚ) (pos : ∀ D ∈ masks, 0 ≤ w D)
    (norm : ∑ D ∈ masks, w D = 1) :
    1 + ∑ D ∈ masks, w D*D.card ≤
        ∑ D ∈ masks, w D*(missed x.primesLE D a H).card := by
  have point (D) (hd : D ∈ masks) : D.card + 1 ≤ (missed x.primesLE D a H).card := by
    by_contra! bad
    exact beyond.not_ge (repair x H D a (sub D hd) (by omega))
  have bound (D) (hd : D ∈ masks) : w D + w D*D.card ≤ w D*(missed x.primesLE D a H).card := by
    have h : (D.card : ℚ) + 1 ≤ (missed x.primesLE D a H).card := by exact_mod_cast point D hd
    simpa [mul_add,add_comm] using mul_le_mul_of_nonneg_left h (pos D hd)
  simpa only [sum_add_distrib,norm] using sum_le_sum bound

end ReparationAmincie687
#print axioms ReparationAmincie687.repair
#print axioms ReparationAmincie687.expectation
