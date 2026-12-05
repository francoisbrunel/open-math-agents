import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace TroisiemeCouvrant687
open Finset MeasureTheory Set

variable {ι : Type*}

/-- The site survives all rows with index strictly below the cutoff. -/
def live (hit : ℕ → ι → Bool) : ℕ → ι → Bool
  | 0, _ => true
  | j+1, n => live hit j n && !(hit j n)

theorem live_iff (hit : ℕ → ι → Bool) (j : ℕ) (n : ι) :
    live hit j n = true ↔ ∀ i < j, hit i n = false := by
  induction j with
  | zero => simp [live]
  | succ j ih =>
    simp only [live, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨prior,last⟩ i hi
      by_cases e : i = j
      · simpa [e] using last
      · exact prior i (by omega)
    · intro prior
      exact ⟨fun i hi => prior i (by omega), prior j (by omega)⟩

section Counting
variable {M : Type*} [AddCommMonoid M]

def stock (S : Finset ι) (w : ι → M) (hit : ℕ → ι → Bool) (j : ℕ) :=
  ∑ n ∈ S, if live hit j n then w n else 0

def firstMass (S : Finset ι) (w : ι → M) (hit : ℕ → ι → Bool) (j : ℕ) :=
  ∑ n ∈ S, if live hit j n && hit j n then w n else 0

theorem step (S : Finset ι) (w : ι → M) (hit : ℕ → ι → Bool) (j : ℕ) :
    stock S w hit (j+1) + firstMass S w hit j = stock S w hit j := by
  unfold stock firstMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  cases a : live hit j n <;> cases b : hit j n <;> simp [live,a,b]

/-- Take S to be the intersection of two prescribed later rows.
Each earlier owner removes its sites from this intersection exactly once. -/
theorem partition (S : Finset ι) (w : ι → M) (hit : ℕ → ι → Bool) (q k : ℕ) :
    stock S w hit (q+k) + ∑ j ∈ range k, firstMass S w hit (q+j) =
      stock S w hit q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ]
    calc
      _ = (stock S w hit ((q+k)+1) + firstMass S w hit (q+k)) +
          ∑ j ∈ range k, firstMass S w hit (q+j) := by ac_rfl
      _ = _ := by rw [step, ih]
end Counting

/-- Integration of the linear-sieve delay equation after the reciprocal
change of variable. In the three-hit law A = 2-t-z and g(s) = s*f(s). -/
theorem delay_integral (g F : ℝ → ℝ) {A q z : ℝ} (hA : 0 < A)
    (hq : 0 < q) (hqz : q ≤ z)
    (deriv : ∀ u ∈ Icc q z, HasDerivAt g (F (A/u-1)) (A/u))
    (integrable : IntervalIntegrable (fun u => F (A/u-1)/u^2) volume q z) :
    (∫ u in q..z, F (A/u-1)/u^2) = g (A/q)/A - g (A/z)/A := by
  have localDeriv (u : ℝ) (hu : u ∈ uIcc q z) :
      HasDerivAt (fun v => -(g (A/v)/A)) (F (A/u-1)/u^2) u := by
    rw [uIcc_of_le hqz] at hu
    have nz : u ≠ 0 := (hq.trans_le hu.1).ne'
    have inner := (hasDerivAt_const u A).div (hasDerivAt_id u) nz
    have hc := (((deriv u hu).comp u inner).div_const A).neg
    change HasDerivAt (fun v => -(g (A/v)/A))
      (-(F (A/u-1) * ((0*u-A*1)/u^2) / A)) u at hc
    have eqn : -(F (A/u-1) * ((0*u-A*1)/u^2) / A) = F (A/u-1)/u^2 := by
      field_simp [hA.ne', nz]
      <;> ring
    rwa [eqn] at hc
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt localDeriv integrable
  rw [total]
  ring

end TroisiemeCouvrant687
#print axioms TroisiemeCouvrant687.live_iff
#print axioms TroisiemeCouvrant687.step
#print axioms TroisiemeCouvrant687.partition
#print axioms TroisiemeCouvrant687.delay_integral
