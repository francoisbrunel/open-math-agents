import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic

namespace TransfertOrdreCentre687
open Filter
open scoped Asymptotics

theorem order {Y R : ℕ → ℕ} {f : ℕ → ℝ} (lower : ∀ x, R x ≤ Y x)
    (upper : ∀ᶠ x : ℕ in atTop, Y x ≤ 3*R (128*x))
    (stable : (fun x : ℕ => f (128*x)) =O[atTop] f)
    (centered : (fun x : ℕ => (R x:ℝ)) =Θ[atTop] f) :
    (fun x : ℕ => (Y x:ℝ)) =Θ[atTop] f := by
  have scale : Tendsto (fun x : ℕ => 128*x) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with x hx
    omega
  have dilation : (fun x : ℕ => (Y x:ℝ)) =O[atTop] (fun x : ℕ => (R (128*x):ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [upper] with x hx
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast hx
  have lo : (fun x : ℕ => (R x:ℝ)) =O[atTop] (fun x : ℕ => (Y x:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),one_mul]
    exact_mod_cast lower x
  exact ⟨dilation.trans ((centered.1.comp_tendsto scale).trans stable),centered.2.trans lo⟩

end TransfertOrdreCentre687
#print axioms TransfertOrdreCentre687.order
