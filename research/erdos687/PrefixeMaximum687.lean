import CategorieProfils687
import InverseNatif687
import TranslationInterdite687

namespace PrefixeMaximum687
open Finset PrefixePrescrit687

/-- The source maximum is attained. Translating that maximizing cover
gives the explicit additive cost for arbitrary prescribed residues. -/
theorem prescribed_maximum (x : ℕ) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ p ∈ P, b p = f p) ∧
      Covers x (Erdos687.Y x - ((∏ p ∈ P, p)-1)) b := by
  obtain ⟨a,h⟩ := Extension687.optimal_cover x
  exact prescribe P pr a f h

/-- In addition to the exact rows, exclude one arbitrary class at
each of a disjoint set of primes through z. -/
theorem mixed_maximum (x z : ℕ) (P Q : Finset ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (qpr : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ z)
    (units : ∀ q ∈ Q, Nat.Coprime q (∏ p ∈ P, p))
    (f h : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ p ∈ P, b p = f p) ∧ (∀ q ∈ Q, ¬ b q ≡ h q [MOD q]) ∧
      Covers x (Erdos687.Y x - (((∏ p ∈ P, p)-1)+(∏ p ∈ P, p)*Erdos687.Y z)) b := by
  classical
  let M := ∏ p ∈ P, p
  obtain ⟨a,af,cov⟩ := prescribed_maximum x P pr f
  have bound : ¬∃ r : ℕ → ℕ, ∀ n ∈ Icc 1 (Erdos687.Y z+1),
      ∃ q ∈ Q, n ≡ r q [MOD q] := by
    rintro ⟨r,hr⟩
    have bad : Green46.IsCoveredByResidues z (Erdos687.Y z+1) := by
      refine ⟨r,?_⟩
      intro n hn
      obtain ⟨q,hq,hit⟩ := hr n hn
      exact ⟨q,(qpr q hq).2,(qpr q hq).1,hit⟩
    have := Transfert687.le_Y_of_covered bad
    omega
  obtain ⟨k,hk,avoid⟩ := TranslationInterdite687.along_progression units bound 0 a h
  let t := M*k
  let b (p : ℕ) := if p ∈ P then f p else a p+p-t%p
  have coord (p : ℕ) (prime : p.Prime) : t+b p ≡ a p [MOD p] := by
    by_cases hp : p ∈ P
    · have dm : p ∣ M := dvd_prod_of_mem (fun n => n) hp
      have dt : p ∣ t := dvd_mul_of_dvd_left dm k
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dt,b,hp,af p hp]
    · have eqn : t%p+b p=a p+p := by
        have := Nat.mod_lt t prime.pos
        simp only [b,if_neg hp]; omega
      have tm : t ≡ t%p [MOD p] := by simp [Nat.ModEq]
      simpa only [eqn,Nat.ModEq,Nat.add_mod_right] using tm.add_right (b p)
  refine ⟨b,fun p hp => by simp [b,hp],?_,?_⟩
  · intro q hq forbidden
    apply avoid q hq
    simpa only [Nat.zero_add] using (forbidden.symm.add_left t).trans (coord q (qpr q hq).1)
  · intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    change n ≤ Erdos687.Y x - ((M-1)+M*Erdos687.Y z) at hi
    have tk : t ≤ M*Erdos687.Y z := Nat.mul_le_mul_left M hk
    have room : t+n ≤ Erdos687.Y x - (M-1) := by omega
    obtain ⟨p,hp,prime,hit⟩ := cov (t+n) (mem_Icc.mpr ⟨by omega,room⟩)
    exact ⟨p,hp,prime,(hit.trans (coord p prime).symm).add_left_cancel' t⟩

/-- Nonmeagreness of the family of eventually bounded anchored
profiles implies a single eventual bound for the catalogue's Y. -/
theorem eventual_bound (F : ℕ → ℕ)
    (large : ¬ IsMeagre (⋃ k, CategorieProfils687.boundedProfiles F k)) :
    ∃ K N D : ℕ, ∀ x ≥ N, Erdos687.Y x ≤ K*F x+D := by
  obtain ⟨K,N,D,h⟩ := CategorieProfils687.uniform F large
  refine ⟨K,N,D,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := Extension687.optimal_cover x
  exact h x hx _ a ha

end PrefixeMaximum687
#print axioms PrefixeMaximum687.prescribed_maximum
#print axioms PrefixeMaximum687.mixed_maximum
#print axioms PrefixeMaximum687.eventual_bound
