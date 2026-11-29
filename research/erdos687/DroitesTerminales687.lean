import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace DroitesTerminales687

/-- The intercept of the point (u,v) at slope d modulo X+d. -/
theorem intercept (X d u v : ℤ) :
    u*X+v ≡ v-u*d [ZMOD X+d] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-u, by ring⟩

/-- After a common translation puts all intercepts inside the fundamental
interval, prime rows are literally lines on the same integer grid. -/
theorem same_line {X d u v U V : ℤ}
    (left : 0≤v-u*d) (left' : v-u*d<X+d)
    (right : 0≤V-U*d) (right' : V-U*d<X+d) :
    (u*X+v ≡ U*X+V [ZMOD X+d]) ↔ v-u*d=V-U*d := by
  have h := intercept X d u v
  have k := intercept X d U V
  constructor
  · intro eqn
    have t := (h.symm.trans eqn).trans k
    change (v-u*d)%(X+d)=(V-U*d)%(X+d) at t
    simpa only [Int.emod_eq_of_lt left left',Int.emod_eq_of_lt right right'] using t
  · intro eqn
    exact (eqn ▸ h).trans k.symm

theorem rectangle {X D K d u v U V : ℤ} (d0 : 0≤d) (dD : d≤D)
    (u0 : 0≤u) (uK : u≤K) (U0 : 0≤U) (UK : U≤K)
    (v0 : K*D≤v) (vX : v<X) (V0 : K*D≤V) (VX : V<X) :
    (u*X+v ≡ U*X+V [ZMOD X+d]) ↔ v-u*d=V-U*d := by
  have lo := mul_le_mul uK dD d0 (u0.trans uK)
  have hi := mul_le_mul UK dD d0 (U0.trans UK)
  have pos := mul_nonneg u0 d0
  have pos' := mul_nonneg U0 d0
  apply same_line <;> omega

end DroitesTerminales687
#print axioms DroitesTerminales687.rectangle
