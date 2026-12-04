import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace PasPrimoriel687

/-- A progression which misses one residue for a full prime period
must have step divisible by that prime. -/
theorem divides_step (q n d a : ℕ) (prime : q.Prime)
    (miss : ∀ j < q, (n+d*j)%q ≠ a%q) : q ∣ d := by
  by_contra no
  have cop := prime.coprime_iff_not_dvd.mpr no
  let g (j : Fin q) : Fin q := ⟨(n+d*j.val)%q,Nat.mod_lt _ prime.pos⟩
  have inj : Function.Injective g := by
    intro i j eqn
    have same : n+d*i.val ≡ n+d*j.val [MOD q] := congrArg Fin.val eqn
    have small := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' n same)
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using small
  obtain ⟨j,hj⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a%q,Nat.mod_lt _ prime.pos⟩
  exact miss j.val j.isLt (congrArg Fin.val hj)

/-- The same early assignment protects the whole progression
W*p,2*W*p,...,k*W*p for every prime p beyond the early cutoff. -/
theorem simultaneous {k z p q j : ℕ} (late : z < p) (primeP : p.Prime)
    (early : q ≤ z) (primeQ : q.Prime) (pos : 0 < j) (small : j ≤ k) :
    (primorial k*p*j)%q ≠ (if q ≤ k then 1 else 0) := by
  by_cases h : q ≤ k
  · have dvd := (primeQ.dvd_primorial_iff.mpr h).trans
      ((dvd_mul_right (primorial k) p).trans (dvd_mul_right (primorial k*p) j))
    simp [h,Nat.mod_eq_zero_of_dvd dvd]
  · simp only [h,ite_false]
    intro zero
    rcases primeQ.dvd_mul.mp (Nat.dvd_of_mod_eq_zero zero) with hit|hit
    · rcases primeQ.dvd_mul.mp hit with fac|fac
      · exact h (primeQ.dvd_primorial_iff.mp fac)
      · have eqn := (Nat.prime_dvd_prime_iff_eq primeQ primeP).mp fac
        omega
    · exact h ((Nat.le_of_dvd pos hit).trans small)

end PasPrimoriel687
#print axioms PasPrimoriel687.divides_step
#print axioms PasPrimoriel687.simultaneous
