import CapaciteBandes687

namespace SeuilPrefixe687

/-- The full covering decision is a cardinality test throughout
the range used for the typical transition of a long prefix. -/
theorem singleton_iff {S P : Finset ℕ} {J b c : ℕ}
    (rangeS : ∀ n ∈ S, n < J)
    (early : ∀ n ∈ S, n%2 ≠ b%2 ∧ n%3 ≠ c%3)
    (cops : ∀ p ∈ P, Nat.Coprime 2 p ∧ Nat.Coprime 6 p)
    (short : ∀ p ∈ P, J ≤ 2*p) :
    Extension687.Completes S P ↔ S.card ≤ P.card := by
  constructor
  · intro done
    have cap := CapaciteBandes687.thresholds rangeS early cops
      (fun p hp => by have := short p hp; omega) done
    have eqn (p : ℕ) (hp : p ∈ P) :
        1 + (if 2*p < J then 1 else 0) + (if 6*p < J then 1 else 0) = (1:ℕ) := by
      have := short p hp
      simp [show ¬2*p < J by omega,show ¬6*p < J by omega]
    rwa [Finset.sum_congr rfl eqn,Finset.sum_const,smul_eq_mul,mul_one] at cap
  · exact Extension687.completes_of_card

end SeuilPrefixe687

#print axioms SeuilPrefixe687.singleton_iff
