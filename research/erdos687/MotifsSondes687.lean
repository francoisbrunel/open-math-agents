import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace MotifsSondes687
open Finset

/-- In a mismatched class every distinct nonzero multiplier forbids
one distinct residue on the prime parameter. -/
theorem forbidden {q : ℕ} [Fact q.Prime] (T : Finset (ZMod q)) (v : ZMod q)
    (nonzero : ∀ t ∈ T, t ≠ 0) (mismatch : v ≠ 0) :
    (T.image (fun t => v/t)).card = T.card ∧
      ∀ s, s ∈ T.image (fun t => v/t) ↔ ∃ t ∈ T, s*t = v := by
  constructor
  · apply card_image_iff.mpr
    intro t ht u hu eqn
    have same := (div_eq_div_iff (nonzero t ht) (nonzero u hu)).mp eqn
    exact (mul_left_cancel₀ mismatch same).symm
  · intro s
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact ⟨t,ht,div_mul_cancel₀ _ (nonzero t ht)⟩
    · rintro ⟨t,ht,h⟩
      exact mem_image.mpr ⟨t,ht,((eq_div_iff (nonzero t ht)).mpr h).symm⟩

/-- Positive slack when the detection scale is the cofactor length
H/p, with alpha=19/10 and eta=23/100. -/
theorem margin : (1:ℝ)/200 < 1-Real.log (5000/1863) := by
  have series := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 199/200) 6
  have h : Real.log (5000/1863) < 199/200 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ series
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

end MotifsSondes687
#print axioms MotifsSondes687.forbidden
#print axioms MotifsSondes687.margin
