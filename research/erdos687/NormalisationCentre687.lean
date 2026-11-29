import Mathlib.Tactic

namespace NormalisationCentre687

/-- Real normalization of the elementary two-interval energy estimate.
L and V are log x and log log x, h is the square root of H, and Z is log z. -/
theorem budget {x H T z Z S L V K h E : ℝ}
    (xp : 0<x) (tp : 0<T) (zp : 0<z) (Zp : 0<Z) (sp : 0<S)
    (lp : 0<L) (vp : 0<V) (kp : 0<K) (hp : 0≤h) (sq : H=h^2)
    (near : H≤K*T) (largeH : L^3≤H) (largeZ : L^3≤z)
    (upper : h*L≤K*x) (cut : h*L≤K*z) (logcut : L≤K*Z)
    (stock : T*V≤K*S*L^2)
    (energy : E≤x*(1+(T+H)/z)+T*H*(32/(z*Z))) :
    (E*L/(x*S)) ≤ K*(1+2*K+32*K^3)/V := by
  have dens : V/S ≤ K*L^2/T := (div_le_div_iff₀ sp tp).mpr (by linarith)
  have height : 0≤H := sq ▸ sq_nonneg _
  have small : L^3/T ≤ K := (div_le_iff₀ tp).mpr (largeH.trans near)
  have span : (T+H)/T ≤ 1+K := (div_le_iff₀ tp).mpr (by linarith)
  have tail : H*L^3/(x*z*Z) ≤ K^3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have product := mul_le_mul upper cut (mul_nonneg hp lp.le) (mul_nonneg kp.le xp.le)
    have all := mul_le_mul product logcut lp.le (by positivity)
    rw [sq]
    nlinarith only [all]
  apply (le_div_iff₀ vp).mpr
  calc
    _ = E*(L/x)*(V/S) := by ring
    _ ≤ (x*(1+(T+H)/z)+T*H*(32/(z*Z)))*(L/x)*(V/S) := by gcongr
    _ ≤ (x*(1+(T+H)/z)+T*H*(32/(z*Z)))*(L/x)*(K*L^2/T) := by gcongr
    _ = K*(L^3/T+((T+H)/T)*(L^3/z)+32*(H*L^3/(x*z*Z))) := by
      field_simp
    _ ≤ K*(K+(1+K)*1+32*K^3) := by
      have short : L^3/z ≤ 1 := (div_le_one zp).mpr largeZ
      gcongr
    _ = _ := by ring

end NormalisationCentre687
#print axioms NormalisationCentre687.budget
