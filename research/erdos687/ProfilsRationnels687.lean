import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace ProfilsRationnels687

def Aligned (q b z : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ p ≤ z, p.Prime → ¬ p ∣ q → q*a p+b ≡ 0 [MOD p]

theorem prime_witness {q b z n : ℕ} {a : ℕ → ℕ} (aligned : Aligned q b z a)
    (prime : (q*n+b).Prime) (large : z < q*n+b)
    (reserved : ∀ p ≤ z, p.Prime → p ∣ q → ¬ n ≡ a p [MOD p]) :
    ∀ p ≤ z, p.Prime → ¬ n ≡ a p [MOD p] := by
  intro p pz pp hit
  by_cases part : p ∣ q
  · exact reserved p pz pp part hit
  · have zero := (((hit.mul_left q).add_right b).trans (aligned p pz pp part))
    rcases (Nat.dvd_prime prime).mp (Nat.modEq_zero_iff_dvd.mp zero) with unit | same
    · exact pp.ne_one unit
    · omega

/-- Up to the square of the cutoff, the surviving indices of a rational
profile are exactly the prime values that avoid the denominator rows. -/
theorem at_square {q b z n : ℕ} {a : ℕ → ℕ} (cop : q.Coprime b)
    (aligned : Aligned q b z a) (two : 2 ≤ q*n+b) (large : z < q*n+b)
    (square : q*n+b ≤ z^2) :
    (∀ p ≤ z, p.Prime → ¬ n ≡ a p [MOD p]) ↔
      (q*n+b).Prime ∧ (∀ p ≤ z, p.Prime → p ∣ q → ¬ n ≡ a p [MOD p]) := by
  constructor
  · intro avoid
    refine ⟨?_,fun p h prime _ => avoid p h prime⟩
    by_contra composite
    let p := (q*n+b).minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have dvd : p ∣ q*n+b := Nat.minFac_dvd _
    have psz : p^2 ≤ z^2 :=
      (Nat.minFac_sq_le_self (by omega : 0 < q*n+b) composite).trans square
    have pz : p ≤ z := by nlinarith
    have nq : ¬ p ∣ q := by
      intro pq
      have pb : p ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left pq n)).mp dvd
      exact pp.ne_one (Nat.eq_one_of_dvd_coprimes cop pq pb)
    have congr := (Nat.modEq_zero_iff_dvd.mpr dvd).trans (aligned p pz pp nq).symm
    exact avoid p pz pp (Nat.ModEq.cancel_left_of_coprime (pp.coprime_iff_not_dvd.mpr nq)
      (Nat.ModEq.add_right_cancel' b congr))
  · rintro ⟨prime,reserved⟩
    exact prime_witness aligned prime large reserved

end ProfilsRationnels687
#print axioms ProfilsRationnels687.prime_witness
#print axioms ProfilsRationnels687.at_square
