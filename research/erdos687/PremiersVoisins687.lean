import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace PremiersVoisins687

/-- A prime beyond the cutoff is protected from every prescribed menu
row if all its positive shifted predecessors are smooth for the prefix. -/
theorem protected_prime {q x y : ℕ} (prime : q.Prime) (large : x < q)
    (J : Finset ℕ) (a : ℕ → ℕ)
    (early : ∀ p, p.Prime → p ≤ y → a p ≡ 0 [MOD p])
    (menu : ∀ p, p.Prime → y < p → p ≤ x →
      a p ≡ 0 [MOD p] ∨ ∃ j ∈ J, a p ≡ j [MOD p])
    (below : ∀ j ∈ J, j < q)
    (smooth : ∀ j ∈ J, (q-j).primeFactors ⊆ y.primesLE) :
    ∀ p, p.Prime → p ≤ x → ¬q ≡ a p [MOD p] := by
  intro p pp ps hit
  have nozero (h : a p ≡ 0 [MOD p]) : False := by
    have div : p ∣ q := (Nat.modEq_iff_dvd' (Nat.zero_le q)).mp (hit.trans h).symm
    have same := (Nat.dvd_prime prime).mp div
    rcases same with one | eq
    · exact pp.ne_one one
    · omega
  by_cases small : p ≤ y
  · exact nozero (early p pp small)
  obtain hz | ⟨j,hj,matchJ⟩ := menu p pp (by omega) ps
  · exact nozero hz
  have jq := below j hj
  have div := (Nat.modEq_iff_dvd' jq.le).mp (hit.trans matchJ).symm
  have mem := Nat.mem_primeFactors.mpr ⟨pp,div,by omega⟩
  exact small (Nat.mem_primesLE.mp (smooth j hj mem)).1

end PremiersVoisins687

#print axioms PremiersVoisins687.protected_prime
