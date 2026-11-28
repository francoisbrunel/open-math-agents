import Occupation687
import RareteQuadratique687

/-! Integer certificates for the upper and lower exact-occupancy tests. -/
namespace QuatreMoments687
open Occupation687

theorem color_majorant (s u : ℕ) :
    3*(if s=u then (1:ℤ) else 0) ≤ trunc s u 0 + trunc s u 1 + trunc s u 2 := by
  rcases lt_trichotomy s u with h | rfl | h
  · simp [split, Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [exact_size]
  · obtain ⟨d,rfl⟩ : ∃ d, s=u+d+1 := ⟨s-u-1,by omega⟩
    have ne : u+d+1 ≠ u := by omega
    have bound := RareteQuadratique687.excess d 1
    have hz : (d:ℤ) ≤ 1+(d.choose 2:ℤ) := by exact_mod_cast bound
    have hp : 0 ≤ ((u+d+1).choose u:ℤ) := by positivity
    simp [ne, above, Nat.choose_one_right] <;>
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hz)]

theorem root_minorant (s u : ℕ) :
    trunc s u 3 ≤ (if s=u then (1:ℤ) else 0) :=
  (sandwich s u 1).1

/-- Integer form of the zero-free comparison law at intensity 5/4.
The support 1, 6, 7 avoids the exact occupancy being tested. -/
theorem comparison :
    457+18+5=480 ∧
    4*(457*1+18*6+5*7)=5*480 ∧
    16*(457*1*0+18*6*5+5*7*6)=25*480 := by decide

/-- No quadratic minorant tested at these three excess sizes can
have a positive Poisson model expectation at intensity 5/4. -/
theorem quadratic_obstruction (a b c : ℝ) (h1 : a+b ≤ 0)
    (h6 : a+6*b+30*c ≤ 0) (h7 : a+7*b+42*c ≤ 0) :
    a+(5/4)*b+(25/16)*c ≤ 0 := by
  linarith only [h1,h6,h7]

/-- Relative tolerances for the lower exact-occupancy estimate
in a target subinterval with intensity at most 2/5. -/
theorem split_target {first next model : ℝ} (hn : 0 ≤ model)
    (h0 : (499/500)*model ≤ first) (h1 : next ≤ (501/500)*(2/5)*model) :
    model/2 ≤ first-next := by linarith only [hn,h0,h1]

end QuatreMoments687
#print axioms QuatreMoments687.color_majorant
#print axioms QuatreMoments687.root_minorant
#print axioms QuatreMoments687.comparison
#print axioms QuatreMoments687.quadratic_obstruction
#print axioms QuatreMoments687.split_target
