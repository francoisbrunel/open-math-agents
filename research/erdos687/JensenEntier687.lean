import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace JensenEntier687
open Finset

private theorem increments (a d k : ℕ) :
    a.choose (k+1) + d*a.choose k ≤ (a+d).choose (k+1) ∧
    (a+d).choose (k+1) ≤ a.choose (k+1) + d*(a+d).choose k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have lo : a.choose k ≤ (a+d).choose k := Nat.choose_le_choose k (by omega)
    have hi : (a+d).choose k ≤ (a+(d+1)).choose k := Nat.choose_le_choose k (by omega)
    have mul := Nat.mul_le_mul_left d hi
    rw [show a+(d+1)=(a+d)+1 by omega, Nat.choose_succ_succ, Nat.succ_mul, Nat.succ_mul]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc] at *
    exact ⟨by omega,by omega⟩

/-- Integer-valued supporting line for a binomial coefficient. -/
theorem tangent (a m k : ℕ) :
    m.choose (k+1) + a*m.choose k ≤ a.choose (k+1) + m*m.choose k := by
  rcases le_total m a with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have lo := (increments m d k).1
    rw [Nat.add_mul]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have hi := (increments a d k).2
    rw [Nat.add_mul]
    omega

/-- If the total load is m per cell plus r, the falling-factorial
moment is bounded by its exact value for the two adjacent loads. -/
theorem factorial_moment {ι : Type*} (C : Finset ι) (load : ι → ℕ) (m r k : ℕ)
    (total : ∑ i ∈ C, load i = C.card*m+r) :
    C.card*m.choose (k+1) + r*m.choose k ≤ ∑ i ∈ C, (load i).choose (k+1) := by
  have h := sum_le_sum (s := C) (fun i _ => tangent (load i) m k)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← sum_mul,total,
    Nat.add_mul,Nat.mul_assoc] at h
  omega

end JensenEntier687
#print axioms JensenEntier687.factorial_moment
