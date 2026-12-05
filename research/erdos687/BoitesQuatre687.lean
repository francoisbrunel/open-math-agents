import Init

namespace BoitesQuatre687

/-- In units of 1/600 the first band coordinate starts at u and
the second at z. Compute a downward-rounded lower bound for
the normalized surplus on this square, in units of 10^(-11). -/
def cell (i j : Nat) : Nat :=
  let u := 200+i
  let z := 200+j
  let upper := 1200-3*(z+1)-1
  let bmax := 1200-u-z
  let numerator := upper*(bmax-2-300)*u
  let denominator := 300*(bmax-upper)*(bmax-u)
  if i < j && 300 < upper then
    (10^11 * 1200 * (numerator-denominator)) /
      ((numerator+denominator)*(u+1)*(z+1)*bmax)
  else 0

def row (i : Nat) : Nat :=
  (List.range 100).foldl (fun s j => s + cell i j) 0

def total : Nat := (List.range 100).foldl (fun acc i => acc + row i) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem integer_sum : total = 420254614 := by rfl

theorem strict_budget : 10^11 < 249 * total := by
  rw [integer_sum]
  decide

end BoitesQuatre687
#print axioms BoitesQuatre687.integer_sum
#print axioms BoitesQuatre687.strict_budget
