import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace MomentDistances687
open Finset

/-- Nonnegative Euler expansion on positive distances. The integer
quotient in each squarefree divisor count gives a one-sided bound
without an accumulated remainder term. -/
theorem majorant (P : Finset ℕ) (H : ℕ) (f : ℕ → ℚ)
    (pr : ∀ p ∈ P, p.Prime) (nn : ∀ p ∈ P, 0≤f p) :
    (∑ j ∈ range H, ∏ p ∈ P.filter (fun p => p∣j+1), (1+f p)) ≤
      H * ∏ p ∈ P, (1+f p/(p:ℚ)) := by
  classical
  have expand (n : ℕ) : (∏ p ∈ P.filter (fun p => p∣n), (1+f p)) =
      ∑ S ∈ P.powerset, if (∏ p ∈ S,p)∣n then ∏ p∈S,f p else 0 := by
    rw [prod_one_add,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [mem_powerset,mem_filter]
    constructor
    · intro h
      have sub : S⊆P := fun p hp => (mem_filter.mp (h hp)).1
      exact ⟨sub,prod_primes_dvd n (fun p hp => (pr p (sub hp)).prime)
        (fun p hp => (mem_filter.mp (h hp)).2)⟩
    · rintro ⟨sub,dv⟩ p hp
      exact mem_filter.mpr ⟨sub hp,(dvd_prod_of_mem id hp).trans dv⟩
  simp_rw [expand]
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hS
  let M := ∏ p∈S,p
  have pos : 0<M := prod_pos (fun p hp => (pr p ((mem_powerset.mp hS) hp)).pos)
  have posQ : (0:ℚ)<M := by exact_mod_cast pos
  have fn : 0≤∏ p∈S,f p := prod_nonneg (fun p hp => nn p ((mem_powerset.mp hS) hp))
  have floorBound : ((H/M:ℕ):ℚ) ≤ (H:ℚ)/M := by
    apply (le_div_iff₀ posQ).mpr
    exact_mod_cast Nat.div_mul_le_self H M
  rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,prod_div_distrib]
  change ((H/M:ℕ):ℚ)*(∏ p∈S,f p) ≤ (H:ℚ)*((∏ p∈S,f p)/(∏ p∈S,(p:ℚ)))
  rw [←Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right floorBound fn).trans_eq (by ring)

end MomentDistances687
#print axioms MomentDistances687.majorant
