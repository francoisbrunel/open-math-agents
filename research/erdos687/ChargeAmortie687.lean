import Mathlib.Tactic

namespace ChargeAmortie687
open Finset

def term (t : ℚ) (j : ℕ) := (1-(j:ℚ))*t^j
def stat (S : Finset ℕ) (X : ℕ → ℕ) (t : ℚ) := ∑ n ∈ S, term t (X n)

theorem tail (t : ℚ) (pos : 0≤t) (small : t≤1/2) (k : ℕ) :
    ((k:ℚ)+1)*t^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have cut : ((k:ℚ)+2)*t ≤ k+1 := by
      nlinarith only [mul_le_mul_of_nonneg_left small (show (0:ℚ)≤k+2 by positivity),
        Nat.cast_nonneg (α:=ℚ) k]
    have step := mul_le_mul_of_nonneg_right cut (pow_nonneg pos k)
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [step,ih]

theorem point (t : ℚ) (pos : 0≤t) (small : t≤1/2) (j : ℕ) :
    (if j=0 then (1:ℚ) else 0)-t^2 ≤ term t j ∧
      term t j ≤ (if j=0 then (1:ℚ) else 0) := by
  rcases j with _ | j
  · simp [term,sq_nonneg]
  rcases j with _ | k
  · simp [term,sq_nonneg]
  have cost := mul_le_mul_of_nonneg_right (tail t pos small k) (sq_nonneg t)
  have nonneg := mul_nonneg (show (0:ℚ) ≤ k+1 by positivity) (pow_nonneg pos (k+2))
  simp only [term,Nat.succ_ne_zero,if_false,Nat.cast_succ,pow_succ] at *
  constructor <;> nlinarith only [cost,nonneg]

theorem bounds (S : Finset ℕ) (X : ℕ → ℕ) (t : ℚ) (pos : 0≤t) (small : t≤1/2) :
    ((S.filter fun n => X n=0).card:ℚ)-S.card*t^2 ≤ stat S X t ∧
      stat S X t ≤ ((S.filter fun n => X n=0).card:ℚ) := by
  have lo := sum_le_sum (s:=S) (fun n _ => (point t pos small (X n)).1)
  have hi := sum_le_sum (s:=S) (fun n _ => (point t pos small (X n)).2)
  rw [sum_sub_distrib] at lo
  rw [card_filter]
  push_cast
  simpa [stat] using And.intro lo hi

end ChargeAmortie687
#print axioms ChargeAmortie687.point
#print axioms ChargeAmortie687.bounds
