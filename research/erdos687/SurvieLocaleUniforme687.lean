import Mathlib.Tactic

namespace SurvieLocaleUniforme687
open Finset

theorem bernoulli (u : ℝ) (hi : u≤1) (k : ℕ) :
    1-(k:ℝ)*u ≤ (1-u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hi)
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [step,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg u)]

def avoiding (U : Finset ℕ) (p : ℕ) :=
  range p \ U.image (fun n => n%p)

theorem count_avoiding (U : Finset ℕ) (p : ℕ) (hp : 0<p)
    (inj : Set.InjOn (fun n : ℕ => n%p) (↑U)) :
    (avoiding U p).card=p-U.card ∧ U.card ≤ p := by
  have incl : U.image (fun n => n%p) ⊆ range p := by
    intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hp)
  constructor
  · simp only [avoiding,card_sdiff_of_subset incl,card_range,card_image_of_injOn inj]
  · simpa only [card_range,card_image_of_injOn inj] using card_le_card incl

theorem joint (U P : Finset ℕ) (pos : ∀ p ∈ P, 0 < p)
    (inj : ∀ p ∈ P, Set.InjOn (fun n : ℕ => n%p) (↑U)) :
    (∏ p ∈ P, ((avoiding U p).card:ℝ)/p) ≤
      (∏ p ∈ P, (1-1/(p:ℝ)))^U.card := by
  rw [←prod_pow]
  apply prod_le_prod₀
  · intros
    positivity
  · intro p hp
    obtain ⟨cnt,le⟩ := count_avoiding U p (pos p hp) (inj p hp)
    have realp : (0:ℝ)<p := by exact_mod_cast pos p hp
    have one : (1:ℝ) ≤ p := by exact_mod_cast pos p hp
    rw [cnt,Nat.cast_sub le]
    calc
      ((p:ℝ)-U.card)/p = 1-U.card*(1/(p:ℝ)) := by field_simp
      _ ≤ _ := bernoulli _ ((div_le_one realp).mpr one) _

theorem subset_sum (S : Finset ℕ) (t : ℝ) :
    (∑ U ∈ S.powerset, t^U.card)=(1+t)^S.card := by
  simpa using (prod_one_add (f:=fun _ : ℕ => t) S).symm

/-- If every fixed subset survives with probability at most rho^|U|,
the exponential moment of the survivor count has the binomial upper bound.
The finite sample may have arbitrary nonnormalized nonnegative masses. -/
theorem moment {α : Type*} (D : Finset α) (mass : α → ℝ) (S : Finset ℕ)
    (alive : α → Finset ℕ) (sub : ∀ a ∈ D, alive a ⊆ S) (rho t : ℝ)
    (ht : 0≤t) (bound : ∀ U ⊆ S,
      (∑ a ∈ D, if U⊆alive a then mass a else 0) ≤ rho^U.card) :
    (∑ a ∈ D, mass a*(1+t)^(alive a).card) ≤ (1+t*rho)^S.card := by
  classical
  have point (a : α) (ha : a∈D) :
      mass a*(1+t)^(alive a).card =
        ∑ U ∈ S.powerset, (if U⊆alive a then mass a else 0)*t^U.card := by
    rw [← subset_sum,mul_sum]
    have eqn : (S.powerset.filter fun U => U⊆alive a)=(alive a).powerset := by
      ext U
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (sub a ha),h⟩⟩
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,eqn]
  rw [sum_congr rfl point,sum_comm,← subset_sum]
  apply sum_le_sum
  intro U hU
  rw [← sum_mul,mul_pow,mul_comm (t^U.card)]
  exact mul_le_mul_of_nonneg_right (bound U (mem_powerset.mp hU)) (pow_nonneg ht _)

end SurvieLocaleUniforme687
#print axioms SurvieLocaleUniforme687.bernoulli
#print axioms SurvieLocaleUniforme687.joint
#print axioms SurvieLocaleUniforme687.moment
