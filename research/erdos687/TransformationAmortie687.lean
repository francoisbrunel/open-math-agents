import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace TransformationAmortie687
open Finset Polynomial

/-- Apply the same truncated Taylor functional to the two monomial
bases z^s and (z-1)^s. -/
def value (t b : ℚ) (k s : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), (-t)^i * (b^(s-i)*(s.choose i:ℚ))

theorem coefficient_shift (t : ℚ) (j i : ℕ) :
    t^(j-i)*(j.choose i:ℚ) =
      ∑ s ∈ range (j+1), ((t-1)^(s-i)*(s.choose i:ℚ))*(j.choose s:ℚ) := by
  have base : (X+C t : ℚ[X]) = (X+C (t-1))+1 := by simp; ring
  have id := congrArg (fun p : ℚ[X] => p.coeff i)
    (show (X+C t : ℚ[X])^j = ∑ s ∈ range (j+1), (X+C (t-1))^s*C (j.choose s:ℚ) by
      conv_lhs => rw [base,add_pow]
      simp)
  simpa only [finsetSum_coeff,coeff_mul_C,coeff_X_add_C_pow] using id

theorem transform (t : ℚ) (k j : ℕ) :
    value t t k j = ∑ s ∈ range (j+1), value t (t-1) k s * (j.choose s:ℚ) := by
  unfold value
  simp_rw [coefficient_shift t j,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  ring

theorem payoff (t : ℚ) (k j : ℕ) :
    value t t k j = t^j * ∑ i ∈ range (k+1), (-1:ℚ)^i*(j.choose i:ℚ) := by
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i≤j
  · have h : t^i*t^(j-i)=t^j := by rw [←pow_add,show i+(j-i)=j by omega]
    rw [show -t=(-1:ℚ)*t by ring,mul_pow]
    linear_combination ((-1:ℚ)^i*(j.choose i:ℚ))*h
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

theorem abs_coefficient (t : ℚ) (ht : 0≤t) (top : t≤1) (k s : ℕ) :
    |value t (t-1) k s| ≤ 1 := by
  classical
  have non : 0≤1-t := by linarith
  let b (i : ℕ) := t^i*((1-t)^(s-i)*(s.choose i:ℚ))
  have pos (i : ℕ) : 0≤b i := by dsimp [b]; positivity
  have total : ∑ i ∈ range (s+1), b i=1 := by
    simp only [b,←mul_assoc,←add_pow]
    simp
  have sub : ∑ i ∈ range (k+1), b i ≤ ∑ i ∈ range (s+1), b i := by
    by_cases h : k≤s
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => pos i)
    · apply le_of_eq (sum_subset (range_mono (by omega : s+1≤k+1)) ?_).symm
      intro i _ out
      have large : s < i := by simpa using out
      simp [b,Nat.choose_eq_zero_of_lt large]
  unfold value
  calc
    _ ≤ ∑ i ∈ range (k+1), |(-t)^i*((t-1)^(s-i)*(s.choose i:ℚ))| := abs_sum_le_sum_abs ..
    _ = ∑ i ∈ range (k+1), b i := by
      apply sum_congr rfl
      intro i _
      simp [b,abs_mul,abs_pow,abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr top)]
    _ ≤ 1 := sub.trans_eq total

end TransformationAmortie687
#print axioms TransformationAmortie687.transform
#print axioms TransformationAmortie687.payoff
#print axioms TransformationAmortie687.abs_coefficient
