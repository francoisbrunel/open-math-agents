import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Max

namespace PetitsDecalages687

/-- If the nonzero shifts all lie below the first prime carrying one,
an uncovered position is either one or that first prime. -/
theorem witness (x : ℕ) (r : ℕ → ℕ)
    (short : ∀ p ∈ x.primesLE, r p ≠ 0 → ∀ q ∈ x.primesLE, r q < p) :
    ∃ k, 1 ≤ k ∧ k ≤ max 1 x ∧ ∀ p ∈ x.primesLE, k%p ≠ r p%p := by
  classical
  let B := x.primesLE.filter fun p => r p ≠ 0
  by_cases live : B.Nonempty
  · let k := B.min' live
    have mem : k ∈ B := Finset.min'_mem _ _
    obtain ⟨inside,nonzero⟩ := Finset.mem_filter.mp mem
    obtain ⟨kx,prime⟩ := Nat.mem_primesLE.mp inside
    refine ⟨k,prime.one_le,kx.trans (le_max_right _ _),?_⟩
    intro p hp hit
    have pp := (Nat.mem_primesLE.mp hp).2
    by_cases zero : r p = 0
    · rw [zero,Nat.zero_mod] at hit
      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hit) with unit | eq
      · exact pp.ne_one unit
      · exact nonzero (eq ▸ zero)
    · have kp : k ≤ p := Finset.min'_le B p (Finset.mem_filter.mpr ⟨hp,zero⟩)
      have small : r p < k := short k inside nonzero p hp
      rw [Nat.mod_eq_of_lt (small.trans_le kp)] at hit
      rcases eq_or_lt_of_le kp with eq | lt
      · rw [eq,Nat.mod_self] at hit
        exact zero hit.symm
      · rw [Nat.mod_eq_of_lt lt] at hit
        omega
  · refine ⟨1,by decide,le_max_left _ _,?_⟩
    intro p hp hit
    have zero : r p = 0 := by
      by_contra nonzero
      exact live ⟨p,Finset.mem_filter.mpr ⟨hp,nonzero⟩⟩
    rw [zero,Nat.zero_mod,Nat.mod_eq_of_lt (Nat.mem_primesLE.mp hp).2.one_lt] at hit
    omega

theorem adjacent (x : ℕ) (r : ℕ → ℕ) (binary : ∀ p ∈ x.primesLE, r p ≤ 1) :
    ∃ k, 1 ≤ k ∧ k ≤ max 1 x ∧ ∀ p ∈ x.primesLE, k%p ≠ r p%p :=
  witness x r fun p hp _ q hq => (binary q hq).trans_lt (Nat.mem_primesLE.mp hp).2.one_lt

end PetitsDecalages687
#print axioms PetitsDecalages687.witness
#print axioms PetitsDecalages687.adjacent
