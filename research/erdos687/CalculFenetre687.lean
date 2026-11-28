import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace CalculFenetre687

private def v : ℚ := 693147180559946/10^15
private def J (t : ℚ) := 517/432-17/12*t+2/3*t^2
private def term (m : ℕ) (t : ℚ) : ℚ :=
  ((m:ℚ)^2+1/3)/(2*(m.factorial:ℚ))*t^(m-2)*(1+(3*t/2-1)/(m:ℚ))

theorem tail_certificate :
    (32781119:ℚ)/10^8 <
    J v - (∑ j ∈ Finset.range 9, term (j+4) v) - term 13 v/(1-14*v/169) := by
  norm_num [v,J,term,Finset.sum_range_succ,Nat.factorial]

end CalculFenetre687
#print axioms CalculFenetre687.tail_certificate
