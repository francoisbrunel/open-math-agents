import Mathlib.Tactic

namespace PointsPrivesCrible687
open Finset

/-- Twice the holes plus sites having exactly one actual remaining owner
dominate the signed two-term count, for every congruence assignment. -/
theorem owners (S : Finset ℕ) (hit : ℕ → Finset ℕ) :
    2*S.card ≤ (∑ n ∈ S, (hit n).card) +
      2*(S.filter fun n => (hit n).card=0).card +
      (S.filter fun n => (hit n).card=1).card := by
  classical
  have point (n : ℕ) : 2 ≤ (hit n).card +
      (if (hit n).card=0 then 2 else 0) +
      (if (hit n).card=1 then 1 else 0) := by split_ifs <;> omega
  have h := sum_le_sum (s:=S) (f:=fun _ => 2) (fun n _ => point n)
  simpa [sum_add_distrib,←sum_filter,mul_comm] using h

def majorant (t : ℚ) := 2*t/(2+t)^2 + (8/9)*t^3/(2+t)^4

/-- Right rectangles for the two nested integrals on [0,2]. The first
component is the sum of the scaled inner upper ordinates, the second
is the corresponding sum of scaled outer upper ordinates. -/
def rectangles : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 =>
    let previous := rectangles i
    let t : ℚ := ((i : ℚ)+1)/128
    let inner := previous.1 + ⌈10000000 * majorant t⌉
    let outer := (inner : ℚ)/(128*10000000) * (2*t)/(9-t^2)
    (inner,previous.2+⌈10000000*outer⌉)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rectangles_value : rectangles 256 = (525971585,195314139) := by
  decide +kernel

theorem rectangles_bound : ((rectangles 256).2:ℚ)/(128*10000000) < 153/1000 := by
  rw [rectangles_value]
  norm_num

theorem room : (1:ℚ)/1000 < 2*(2/13-153/1000) := by norm_num

end PointsPrivesCrible687
#print axioms PointsPrivesCrible687.owners
#print axioms PointsPrivesCrible687.rectangles_value
#print axioms PointsPrivesCrible687.rectangles_bound
#print axioms PointsPrivesCrible687.room
