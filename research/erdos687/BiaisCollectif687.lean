import GramCrible687

namespace BiaisCollectif687
open Finset

/-- The energy estimate also controls row choices optimized against an
arbitrary signed demand on the surviving sites. -/
theorem dual {ι κ : Type*} (P : Finset ι) (J : Finset κ) (A : κ → ι → ℝ)
    (d : ι → ℝ) (W b : κ → ℝ) (C : ℝ) (cpos : 0≤C) (pos : ∀ p∈P, 0<d p)
    (nonneg : ∀ j∈J, 0≤W j)
    (upper : ∀ v : ι → ℝ, (∑ j ∈ J, W j*(∑ p ∈ P,A j p*v p)^2) ≤
      C*∑ p ∈ P,d p*(v p)^2) :
    (∑ p ∈ P, (∑ j ∈ J,W j*b j*A j p)^2/d p) ≤ C*∑ j ∈ J,W j*(b j)^2 := by
  let F (p : ι) := ∑ j ∈ J,W j*b j*A j p
  let v (p : ι) := F p/d p
  let S (j : κ) := ∑ p ∈ P,A j p*v p
  let U := ∑ p ∈ P,F p^2/d p
  change U≤_
  have dp : (∑ p ∈ P,d p*v p^2)=U := by
    apply sum_congr rfl
    intro p hp
    dsimp [v]
    field_simp [(pos p hp).ne']
  have pair : (∑ j ∈ J,W j*b j*S j)=U := by
    simp only [S,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    change _=F p^2/d p
    calc
      _ = (∑ j ∈ J,W j*b j*A j p)*v p := by simp only [sum_mul,mul_assoc]
      _ = _ := by change F p*v p=_; dsimp [v]; ring
  let X (j : κ) := Real.sqrt (W j)*b j
  let Y (j : κ) := Real.sqrt (W j)*S j
  have xy : (∑ j ∈ J,X j*Y j)=U := by
    rw [←pair]
    apply sum_congr rfl
    intro j hj
    dsimp [X,Y]
    linear_combination (b j*S j)*Real.sq_sqrt (nonneg j hj)
  have xx : (∑ j ∈ J,X j^2)=∑ j ∈ J,W j*(b j)^2 := by
    apply sum_congr rfl
    intro j hj
    simp [X,mul_pow,Real.sq_sqrt (nonneg j hj)]
  have yy : (∑ j ∈ J,Y j^2)=∑ j ∈ J,W j*(S j)^2 := by
    apply sum_congr rfl
    intro j hj
    simp [Y,mul_pow,Real.sq_sqrt (nonneg j hj)]
  have cs := sum_mul_sq_le_sq_mul_sq J X Y
  rw [xy,xx,yy] at cs
  have bound := upper v
  rw [dp] at bound
  have mass : 0≤∑ j ∈ J,W j*(b j)^2 := sum_nonneg fun j hj => mul_nonneg (nonneg j hj) (sq_nonneg _)
  have u0 : 0≤U := sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (pos p hp).le
  have cu : U^2 ≤ (∑ j ∈ J,W j*(b j)^2)*(C*U) :=
    cs.trans (mul_le_mul_of_nonneg_left bound mass)
  rcases eq_or_lt_of_le u0 with zero|positive
  · rw [←zero]; exact mul_nonneg cpos mass
  · apply (le_of_mul_le_mul_right _ positive)
    nlinarith only [cu]

end BiaisCollectif687
#print axioms BiaisCollectif687.dual
