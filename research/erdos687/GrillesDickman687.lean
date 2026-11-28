import OAI.NumberTheory.Jacobsthal.Renewal.DickmanMoments
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic

namespace GrillesDickman687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay
open scoped BigOperators

theorem quadrature (n p : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, rho (((p+i+1:ℕ):ℝ)/n)) ≤ (p+n:ℕ)*rho (((p+n:ℕ):ℝ)/n) ∧
    ((p+n:ℕ):ℝ)*rho (((p+n:ℕ):ℝ)/n) ≤ ∑ i ∈ Finset.range n, rho (((p+i:ℕ):ℝ)/n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let f := fun x : ℝ => rho (x/n)
  have mono : Antitone f := fun _ _ h => rho_antitone (div_le_div_of_nonneg_right h hp.le)
  have hi := rho_unit_integral (u := ((p:ℝ)+n)/n) ((le_div_iff₀ hp).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) p]))
  have integral : (∫ t in (p:ℝ)..(p:ℝ)+n, f t) = ((p:ℝ)+n)*rho (((p:ℝ)+n)/n) := by
    rw [show f = fun t : ℝ => rho (t/n) from rfl,intervalIntegral.integral_comp_div rho hp.ne']
    rw [show (p:ℝ)/n = ((p:ℝ)+n)/n-1 by field_simp; ring,← hi,smul_eq_mul]
    field_simp
  have h₁ := AntitoneOn.sum_le_integral (a := n) (x₀ := (p:ℝ)) (mono.antitoneOn _)
  have h₂ := AntitoneOn.integral_le_sum (a := n) (x₀ := (p:ℝ)) (mono.antitoneOn _)
  rw [integral] at h₁ h₂
  simpa only [f,Nat.cast_add,Nat.cast_one,add_assoc] using And.intro h₁ h₂

theorem sandwich {n : ℕ} (hn : 0 < n) (r : ℕ → ℝ)
    (initial : ∀ k ≤ n, r k = 1)
    (renew : ∀ p : ℕ, ((p+n:ℕ):ℝ)*r (p+n) = ∑ i ∈ Finset.range n, r (p+i))
    (k : ℕ) : rho ((k:ℝ)/n) ≤ r k ∧ r k ≤ rho (((k+1:ℕ):ℝ)/(n+1)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have np : (0:ℝ) < n := by exact_mod_cast hn
    by_cases hsmall : k ≤ n
    · have hk : (k:ℝ) ≤ n := by exact_mod_cast hsmall
      rw [initial k hsmall,rho_initial ((div_le_one np).mpr hk),
        rho_initial ((div_le_one (by positivity)).mpr (by push_cast; linarith))]
      exact ⟨le_rfl,le_rfl⟩
    let p := k-n
    have pk : p+n=k := Nat.sub_add_cancel (by omega)
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have left := (quadrature n p hn).2
    have right := (quadrature (n+1) p (by omega)).1
    rw [Finset.sum_range_succ] at right
    have rl := renew p
    have lower := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      (ih (p+i) (by have := Finset.mem_range.mp hi; omega)).1)
    have upper := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      (ih (p+i) (by have := Finset.mem_range.mp hi; omega)).2)
    rw [pk] at left rl
    rw [show p+(n+1)=k+1 by omega,pk] at right
    push_cast at right upper ⊢
    constructor
    · exact (le_of_mul_le_mul_left ((left.trans lower).trans_eq rl.symm) kp)
    · apply le_of_mul_le_mul_left (a := (k:ℝ)) _ kp
      linarith only [right,upper,rl]

end GrillesDickman687

#print axioms GrillesDickman687.sandwich
