import Mathlib.Tactic

namespace DispersionSignes687
open Finset

/-- A feasible signed palette has a bounded imbalance at every site. -/
theorem imbalance {a b : ℕ} (ha : 1≤a) (hb : 1≤b) :
    ((a:ℝ)-b)^2 ≤ ((a:ℝ)+b-2)^2 := by
  have ra : (1:ℝ)≤a := by exact_mod_cast ha
  have rb : (1:ℝ)≤b := by exact_mod_cast hb
  exact sq_le_sq' (by linarith) (by linarith)

/-- A diagonal lower bound on the signed incidence quadratic form
can exclude every orientation at once. -/
theorem obstruction {J P : Type*} (rows : Finset J) (primes : Finset P)
    (A : J → P → ℝ) (weight room : J → ℝ) (u : P → ℝ)
    (nonneg : ∀ j ∈ rows, 0≤weight j)
    (form : ∀ v : P → ℝ, (∑ p ∈ primes, u p*(v p)^2) ≤
      ∑ j ∈ rows, weight j*(∑ p ∈ primes, A j p*v p)^2)
    (gap : (∑ j ∈ rows, weight j*(room j)^2) < ∑ p ∈ primes, u p) :
    ¬∃ s : P → ℝ, (∀ p ∈ primes, (s p)^2=1) ∧
      ∀ j ∈ rows, (∑ p ∈ primes, A j p*s p)^2 ≤ (room j)^2 := by
  rintro ⟨s,unit,ok⟩
  have norm : (∑ p ∈ primes, u p*(s p)^2) = ∑ p ∈ primes, u p :=
    sum_congr rfl fun p hp => by rw [unit p hp,mul_one]
  have low := form s
  rw [norm] at low
  exact gap.not_ge (low.trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ok j hj) (nonneg j hj)))

/-- Coherent Fano incidence forces a monochromatic triple even in
the absence of any two-literal constraints. This identity gives its
second-moment certificate directly from the seven signed counts. -/
theorem seven (a b c d e f g : ℝ) :
    (a+b+c)^2 + (a+d+e)^2 + (a+f+g)^2 + (b+d+f)^2 +
      (b+e+g)^2 + (c+d+g)^2 + (c+e+f)^2 =
      2*(a^2+b^2+c^2+d^2+e^2+f^2+g^2)+(a+b+c+d+e+f+g)^2 := by ring

theorem triple_obstruction {a b c d e f g : ℝ}
    (unit : a^2+b^2+c^2+d^2+e^2+f^2+g^2=7) :
    ¬((a+b+c)^2≤1 ∧ (a+d+e)^2≤1 ∧ (a+f+g)^2≤1 ∧
      (b+d+f)^2≤1 ∧ (b+e+g)^2≤1 ∧ (c+d+g)^2≤1 ∧ (c+e+f)^2≤1) := by
  rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have eqn := seven a b c d e f g
  rw [unit] at eqn
  linarith [sq_nonneg (a+b+c+d+e+f+g)]

end DispersionSignes687
#print axioms DispersionSignes687.imbalance
#print axioms DispersionSignes687.obstruction
#print axioms DispersionSignes687.triple_obstruction
