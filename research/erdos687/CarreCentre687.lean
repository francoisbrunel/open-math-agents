import EnergieCentre687

namespace CarreCentre687
open Finset

/-- Bounding both populations by the occupancy of the long interval
removes the mixed term, uniformly when x is at most twice its length. -/
theorem square {S U P : Finset ℕ} {d H z : ℕ} (a : ℕ → ℕ)
    (sub : S ⊆ U) (domain : U ⊆ Ico d (d+H)) (hz : 2≤z)
    (prime : ∀ p ∈ P, z<p ∧ p.Prime) :
    (∑ p ∈ P, (EnergieCentre687.hits S a p:ℝ)*EnergieCentre687.hits U a p) ≤
    2*P.card + 64*(H:ℝ)^2/((z:ℝ)*Real.log z) := by
  calc
    _ ≤ ∑ p ∈ P, (2+2*(H:ℝ)^2*(1/(p:ℝ)^2)) := by
      apply sum_le_sum
      intro p hp
      have cap {V : Finset ℕ} (v : V ⊆ Ico d (d+H)) :
          (EnergieCentre687.hits V a p:ℝ) ≤ 1+(H:ℝ)/p := by
        have h : (EnergieCentre687.hits V a p:ℝ) ≤ (↑(H/p):ℝ)+1 := by
          exact_mod_cast EnergieCentre687.row a v
        linarith [Nat.cast_div_le (α := ℝ) (m := H) (n := p)]
      have b := mul_le_mul (cap (sub.trans domain)) (cap domain)
        (show 0 ≤ (EnergieCentre687.hits U a p:ℝ) by positivity) (by positivity)
      calc
        _ ≤ _ := b
        _ ≤ 2+2*((H:ℝ)/p)^2 := by nlinarith [sq_nonneg ((H:ℝ)/p-1)]
        _ = _ := by ring
    _ = 2*P.card+(2*(H:ℝ)^2)*(∑ p ∈ P, 1/(p:ℝ)^2) := by
      rw [sum_add_distrib,mul_sum]
      simp [mul_comm]
    _ ≤ 2*P.card+(2*(H:ℝ)^2)*(32/((z:ℝ)*Real.log z)) := by
      have tail := QueuePremiers687.reciprocal_squares P hz prime
      gcongr
    _ = _ := by ring

/-- At the source height T=floor(z²/log²z), a comparable total
length has mean repair cost O(z/(log z log log z)). -/
theorem source_budget {H T z Z V S c B E : ℝ}
    (hp : 0≤H) (tp : 0<T) (zp : 0<z) (lp : 0<Z) (vp : 0<V)
    (sp : 0<S) (cp : 0<c) (bp : 0<B) (short : H≤B*T)
    (raw : T≤z^2/Z^2) (logs : Z^3≤z) (stock : c*T*V/Z^2≤S)
    (energy : E≤4*H+64*H^2/(z*Z)) :
    E/S ≤ ((4*B+64*B^2)/c)*z/(Z*V) := by
  have tbound := (le_div_iff₀ (sq_pos_of_pos lp)).mp raw
  have small : H*Z^3 ≤ B*T*z := by
    simpa only [mul_assoc] using mul_le_mul short logs (pow_nonneg lp.le _) (by positivity)
  have big : H^2*Z^2 ≤ B^2*T*z^2 := calc
    _ ≤ (B*T)^2*Z^2 := by gcongr
    _ = (B^2*T)*(T*Z^2) := by ring
    _ ≤ _ := by gcongr
  apply (div_le_iff₀ sp).mpr
  calc
    E ≤ 4*H+64*H^2/(z*Z) := energy
    _ ≤ 4*(B*T*z/Z^3)+64*(B^2*T*z/Z^3) := by
      have one := (le_div_iff₀ (pow_pos lp 3)).mpr small
      have two : H^2/(z*Z) ≤ B^2*T*z/Z^3 := by
        rw [show B^2*T*z/Z^3 = (B^2*T*z^2/Z^2)/(z*Z) by field_simp]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos lp)).mpr big) (by positivity)
      rw [mul_div_assoc 64]
      exact add_le_add (mul_le_mul_of_nonneg_left one (by norm_num))
        (mul_le_mul_of_nonneg_left two (by norm_num))
    _ = (4*B+64*B^2)*z*T/Z^3 := by ring
    _ = (((4*B+64*B^2)/c)*z/(Z*V))*(c*T*V/Z^2) := by field_simp
    _ ≤ _ := by gcongr

end CarreCentre687
#print axioms CarreCentre687.square
#print axioms CarreCentre687.source_budget
