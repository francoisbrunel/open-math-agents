import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace PrefixePredicteur687

/-- Upper Darboux sum on [.89,.92] × [.89,1] with mesh 1/1000.
Each summand is rounded up separately, in billionths. -/
def upperCell (i j : Nat) : Nat :=
  let s := 891+i
  let t := 891+j
  let d := s*t*(1996-s-t)
  (2000*10^9+d-1)/d

def upperBudget : Nat :=
  (List.range 30).foldl (fun u i =>
    u + (List.range 110).foldl (fun v j => v + upperCell i j) 0) 0

/-- Lower Darboux sum for the cost at the left endpoint .89.
Each term is rounded down in hundred-millionths. -/
def lowerBudget : Nat :=
  (List.range 110).foldl (fun u j =>
    let t := 890+j
    u + 2000*10^8/(t*(1106-t))) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper_eval : upperBudget = 55823546 := by rfl

set_option maxRecDepth 20000 in
theorem lower_eval : lowerBudget = 149373983 := by rfl

/-- After reserving error slack in the rejection threshold and the
single-row cap, forced primes carry more than 1/15 of the harmonic mass. -/
theorem prediction_margin :
    let θ : ℚ := 499/250
    let a : ℚ := 89/100
    let b : ℚ := 92/100
    let v := (θ-a)*(θ-1)*b/(a*(θ-b))-1
    (149/100:ℚ) < (lowerBudget:ℚ)/10^8 ∧
      2/(θ-b) < (186/100:ℚ) ∧
      (upperBudget:ℚ)/10^9 + ((1:ℚ)/100000 + (186/100-149/100)/15)*((b-a)/a)
        < (2/θ)*(v-v^2/2) := by
  rw [lower_eval,upper_eval]
  norm_num

end PrefixePredicteur687
#print axioms PrefixePredicteur687.upper_eval
#print axioms PrefixePredicteur687.lower_eval
#print axioms PrefixePredicteur687.prediction_margin
