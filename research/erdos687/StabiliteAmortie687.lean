import ChargeAmortie687

namespace StabiliteAmortie687
open Finset

/-- Variation of the signed site weight when adding one congruence hit. -/
theorem increment (t : ℚ) (ht : 0≤t) (top : t≤1) (j : ℕ) :
    |ChargeAmortie687.term t (j+1)-ChargeAmortie687.term t j| ≤ (2*t)^j := by
  have id : ChargeAmortie687.term t (j+1)-ChargeAmortie687.term t j =
      ((j:ℚ)*(1-t)-1)*t^j := by
    simp [ChargeAmortie687.term,pow_succ]
    ring
  have exponential : (j:ℚ)+1≤(2:ℚ)^j := by
    clear id
    induction j with
    | zero => norm_num
    | succ j ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α:=ℚ) j]
  have bound : |(j:ℚ)*(1-t)-1|≤(2:ℚ)^j := by
    rw [abs_le]
    constructor
    · nlinarith only [exponential,Nat.cast_nonneg (α:=ℚ) j,
        mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) (sub_nonneg.mpr top)]
    · nlinarith only [exponential,mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) ht]
  rw [id,abs_mul,abs_of_nonneg (pow_nonneg ht _),mul_pow]
  exact mul_le_mul_of_nonneg_right bound (pow_nonneg ht _)

/-- The old load controls all subsequent changes, even if several new
rows hit the same site. -/
theorem many (t : ℚ) (ht : 0≤t) (small : t≤1/2) (j k : ℕ) :
    |ChargeAmortie687.term t (j+k)-ChargeAmortie687.term t j| ≤ k*(2*t)^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := increment t ht (by linarith) (j+k)
    have decay : (2*t)^(j+k) ≤ (2*t)^j := by
      apply pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have triangle := abs_sub_le (ChargeAmortie687.term t (j+k+1))
      (ChargeAmortie687.term t (j+k)) (ChargeAmortie687.term t j)
    rw [Nat.cast_succ,← Nat.add_assoc j k 1]
    linarith only [a,decay,ih,triangle]

theorem band (S P : Finset ℕ) (row : ℕ → ℕ → Bool) (old : ℕ → ℕ)
    (t : ℚ) (ht : 0≤t) (small : t≤1/2) :
    |(∑ n ∈ S, ChargeAmortie687.term t (old n+(P.filter fun p => row p n).card))-
      (∑ n ∈ S, ChargeAmortie687.term t (old n))| ≤
      ∑ p ∈ P, ∑ n ∈ S.filter (fun n => row p n), (2*t)^(old n) := by
  classical
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, (((P.filter fun p => row p n).card):ℚ)*(2*t)^(old n) :=
      sum_le_sum fun n _ => many t ht small _ _
    _ = _ := by
      simp_rw [← nsmul_eq_mul,← sum_const,sum_filter]
      rw [sum_comm]

/-- Explicit exceptional-profile count from any verified variance budget. -/
theorem exceptional {α : Type*} (S : Finset α) (F : α → ℚ) (m d : ℚ)
    (hd : 0 ≤ d) [DecidablePred fun a => F a ≤ m-d] :
    (((S.filter fun a => F a ≤ m-d).card):ℚ)*d^2 ≤ ∑ a ∈ S, (F a-m)^2 := by
  classical
  let bad := S.filter fun a => F a ≤ m-d
  calc
    _ = ∑ _a ∈ bad, d^2 := by simp [bad,nsmul_eq_mul]
    _ ≤ ∑ a ∈ bad, (F a-m)^2 := by
      apply sum_le_sum
      intro a ha
      have h := (mem_filter.mp ha).2
      have lt : d≤m-F a := by linarith
      nlinarith only [sq_le_sq' (by linarith : - (m-F a) ≤ d) lt]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end StabiliteAmortie687
#print axioms StabiliteAmortie687.increment
#print axioms StabiliteAmortie687.band
#print axioms StabiliteAmortie687.exceptional
