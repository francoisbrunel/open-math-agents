import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace DensiteRayon687
open MeasureTheory intervalIntegral

/-- Total variation over translated windows on the logarithmic cutoff axis. -/
theorem window (F : ℝ → ℝ) (mono : Monotone F) (pos : ∀ t, 0 ≤ F t)
    {h T : ℝ} (hh : 0 ≤ h) :
    (∫ t in h..T, (F (t+h) - F (t-h))) ≤ 2*h*F (T+h) := by
  have add : Monotone (fun t : ℝ => F (t+h)) := fun _ _ ht => mono (by linarith)
  have sub : Monotone (fun t : ℝ => F (t-h)) := fun _ _ ht => mono (sub_le_sub_right ht _)
  rw [integral_sub add.intervalIntegrable sub.intervalIntegrable,
    integral_comp_add_right, integral_comp_sub_right, sub_self]
  have pieces (a b c : ℝ) := integral_add_adjacent_intervals
    (mono.intervalIntegrable (μ := volume) (a := a) (b := b))
    (mono.intervalIntegrable (μ := volume) (a := b) (b := c))
  have start := integral_nonneg_of_forall (μ := volume) (a := 0) (b := h+h) (by linarith) pos
  have last := integral_mono_on (μ := volume) (a := T-h) (b := T+h) (by linarith)
    mono.intervalIntegrable (g := fun _ => F (T+h)) intervalIntegrable_const
    (fun t ht => mono ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at last
  linarith [pieces 0 (h+h) (T+h), pieces 0 (T-h) (T+h)]

end DensiteRayon687
#print axioms DensiteRayon687.window
