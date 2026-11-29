import Mathlib.Tactic

namespace TroisiemeDiviseur687
open Finset

def later (A : Finset ℕ) := A.filter fun r => 2 ≤ (A.filter (· < r)).card

/-- Count each hit after the first two once, with no alternating loss
from four or more hits at the same site. -/
theorem later_count (A : Finset ℕ) : (later A).card=A.card-2 := by
  classical
  induction A using Finset.induction_on_max with
  | empty => simp [later]
  | insert m A top ih =>
    have absent : m∉A := fun h => (lt_irrefl m) (top m h)
    have old (r : ℕ) (hr : r∈A) :
        ((insert m A).filter (· < r))=A.filter (· < r) := by simp [filter_insert,not_lt.mpr (top r hr).le]
    have atM : (insert m A).filter (· < m)=A := by
      simp [filter_insert,filter_eq_self.mpr top]
    have form : later (insert m A) = if 2≤A.card then insert m (later A) else later A := by
      ext r
      by_cases hm : r=m
      · subst r
        by_cases size : 2≤A.card <;> simp [later,atM,size,absent]
      · by_cases hr : r∈A
        · by_cases size : 2≤A.card <;> simp [later,hm,hr,old r hr,size]
        · by_cases size : 2≤A.card <;> simp [later,hm,hr,size]
    have missing : m∉later A := fun h => absent (mem_filter.mp h).1
    rw [form,card_insert_of_notMem absent]
    split_ifs <;> simp [card_insert_of_notMem missing,ih] <;> omega

theorem exact_credit (A : Finset ℕ) :
    2+(later A).card = A.card+(if A.card=0 then 2 else 0)+(if A.card=1 then 1 else 0) := by
  rw [later_count]
  split_ifs <;> omega

end TroisiemeDiviseur687
#print axioms TroisiemeDiviseur687.later_count
#print axioms TroisiemeDiviseur687.exact_credit
