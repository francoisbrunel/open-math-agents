import Mathlib.Tactic

namespace GramCrible687
open Finset

/-- A symmetric error matrix acts on every real vector with the same
diagonal envelope, given by its absolute row sums. -/
theorem envelope {ι : Type*} (P : Finset ι) (K : ι → ι → ℝ)
    (sym : ∀ i j, K i j=K j i) (v : ι → ℝ) :
    |∑ i ∈ P, ∑ j ∈ P, K i j*v i*v j| ≤
      ∑ i ∈ P, (∑ j ∈ P, |K i j|)*(v i)^2 := by
  let a (i j : ι) := |K i j| * (v i)^2
  have term (i j : ι) : |K i j*v i*v j| ≤ (a i j + a j i)/2 := by
    simp only [abs_mul]
    dsimp [a]
    rw [←sym i j]
    have mid : |v i| * |v j|≤((v i)^2+(v j)^2)/2 := by
      nlinarith [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
    nlinarith [mul_le_mul_of_nonneg_left mid (abs_nonneg (K i j))]
  calc
    _ ≤ ∑ i ∈ P, |∑ j ∈ P, K i j*v i*v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, (a i j+a j i)/2 := by
      apply sum_le_sum
      intro i _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => term i j)
    _ = ((∑ i ∈ P, ∑ j ∈ P, a i j)+(∑ i ∈ P, ∑ j ∈ P, a j i))/2 := by
      simp only [←sum_div, sum_add_distrib]
    _ = ∑ i ∈ P, (∑ j ∈ P, |K i j|)*(v i)^2 := by
      have swap : (∑ i ∈ P, ∑ j ∈ P, a j i)= ∑ i ∈ P, ∑ j ∈ P, a i j := sum_comm
      rw [swap]
      simp only [a,sum_mul]
      ring

def entry {ι κ : Type*} (J : Finset κ) (W : κ → ℝ) (A : κ → ι → ℝ) (p q : ι) :=
  ∑ j ∈ J, W j*A j p*A j q

private theorem expand {ι κ : Type*} (P : Finset ι) (J : Finset κ)
    (W : κ → ℝ) (A : κ → ι → ℝ) (v : ι → ℝ) :
    (∑ j ∈ J, W j*(∑ p ∈ P, A j p*v p)^2) =
      ∑ p ∈ P, ∑ q ∈ P, entry J W A p q*v p*v q := by
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, ∑ q ∈ P, W j*A j p*A j q*v p*v q := by
      apply sum_congr rfl
      intro j _
      simp only [pow_two,sum_mul,mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      ring
    _ = _ := by
      rw [sum_comm (s:=J) (t:=P)]
      apply sum_congr rfl
      intro p _
      rw [sum_comm (s:=J) (t:=P)]
      simp only [entry,sum_mul]

/-- Uniform control of the full signed energy, including arbitrary
orientations and arbitrary real coefficients. -/
theorem energy {ι κ : Type*} [DecidableEq ι] (P : Finset ι) (J : Finset κ)
    (W : κ → ℝ) (A : κ → ι → ℝ) (d v : ι → ℝ) (err : ℝ)
    (rows : ∀ p ∈ P, (∑ q ∈ P, |entry J W A p q - (if p=q then d p else 0)|) ≤ err*d p) :
    |(∑ j ∈ J, W j*(∑ p ∈ P, A j p*v p)^2) - (∑ p ∈ P, d p*(v p)^2)| ≤
      err*(∑ p ∈ P, d p*(v p)^2) := by
  let K (p q : ι) := entry J W A p q - if p=q then d p else 0
  have sym (p q : ι) : K p q=K q p := by
    by_cases eqn : p=q
    · subst q; rfl
    · simp only [K,eqn,Ne.symm eqn,if_false,sub_zero,entry]
      apply sum_congr rfl
      intro j _
      ring
  have diff : (∑ p ∈ P, ∑ q ∈ P, K p q*v p*v q) =
      (∑ j ∈ J, W j*(∑ p ∈ P, A j p*v p)^2)-(∑ p ∈ P, d p*(v p)^2) := by
    rw [expand P J W A v, ←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    simp [K,sub_mul,sum_sub_distrib,ite_mul, hp,pow_two,mul_assoc]
  rw [←diff,mul_sum]
  exact (envelope P K sym v).trans (sum_le_sum fun p hp => by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (rows p hp) (sq_nonneg (v p)))

/-- A surviving site where every row has the same orientation gives
a necessary lower bound on the energy, even after earlier sieving. -/
theorem peak {ι κ : Type*} (P : Finset ι) (J : Finset κ) (W : κ → ℝ) (A : κ → ι → ℝ)
    {j : κ} (inside : j∈J) (nonneg : ∀ i ∈ J, 0≤W i) (full : W j=1)
    (align : ∀ p ∈ P, A j p=1) :
    (P.card:ℝ)^2 ≤ ∑ i ∈ J, W i*(∑ p ∈ P, A i p)^2 := by
  have row : (∑ p ∈ P, A j p) = (P.card:ℝ) := by
    simpa using sum_congr rfl align
  calc
    _ = W j*(∑ p ∈ P,A j p)^2 := by rw [row,full,one_mul]
    _ ≤ _ := single_le_sum (f:=fun i => W i*(∑ p ∈ P,A i p)^2)
      (fun i hi => mul_nonneg (nonneg i hi) (sq_nonneg _)) inside

end GramCrible687
#print axioms GramCrible687.energy
#print axioms GramCrible687.peak
