import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Choose a fixed exponent after comparing the square-root gain of the
lower semilinear sieve with the cost of the remaining prime classes. -/
namespace DemiCrible687

theorem vector_lower {I J L M U V : ℝ}
    (hL : L ≤ I) (hM : M ≤ J) (hU : I ≤ U) (hV : J ≤ V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    U * M - (U - L) * V ≤ I * J := by
  have hj := mul_nonneg (sub_nonneg.mpr hM) hu
  have cross := mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hV)
  nlinarith only [hj, cross, mul_nonneg (sub_nonneg.mpr hL) hv]

theorem positive_margin {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 / 20 ∧ C * ν ≤ c * Real.sqrt ν / 4 ∧
      1 / (1 / 2 + ν) < 2 := by
  let t : ℝ := min (1 / 10) (c / (4 * (C + 1)))
  have den : 0 < 4 * (C + 1) := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos hc den)
  have cap : t ≤ 1 / 10 := min_le_left _ _
  have small : t * (4 * (C + 1)) ≤ c :=
    (le_div_iff₀ den).mp (min_le_right _ _)
  have slope : C * t ≤ c / 4 := by linarith
  refine ⟨t ^ 2, sq_pos_of_pos ht, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right cap ht.le, cap]
  · rw [Real.sqrt_sq ht.le]
    nlinarith only [mul_le_mul_of_nonneg_right slope ht.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [sq_pos_of_pos ht]

theorem survivors {ν c C Hscale stock late extra : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hscale : 0 < Hscale)
    (hstock : c * Real.sqrt ν * Hscale ≤ stock)
    (hlate : late ≤ C * ν * Hscale)
    (hcost : C * ν ≤ c * Real.sqrt ν / 4)
    (hextra : extra ≤ c * Real.sqrt ν / 4 * Hscale) :
    0 < stock - late - extra := by
  have margin := mul_le_mul_of_nonneg_right hcost hscale.le
  have pos := mul_pos (mul_pos hc (Real.sqrt_pos.2 hν)) hscale
  linarith

end DemiCrible687
#print axioms DemiCrible687.vector_lower
#print axioms DemiCrible687.positive_margin
#print axioms DemiCrible687.survivors
