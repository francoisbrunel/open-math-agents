import MargesPaires687

namespace LoiSansTrou687
open Finset MargesPaires687

theorem product_nonneg (P A : Finset ℕ) (u : ℕ → ℚ)
    (inside : A⊆P) (lo : ∀ p ∈ P, 0≤u p) (hi : ∀ p ∈ P, u p≤1) :
    0 ≤ independent P u A :=
  mul_nonneg (prod_nonneg fun p hp => lo p (inside hp))
    (prod_nonneg fun p hp => sub_nonneg.mpr (hi p (mem_sdiff.mp hp).1))

/-- A genuine nonnegative probability law on subsets with no empty atom
and exactly the independent first two hit marginals. -/
theorem possible (P : Finset ℕ) (u : ℕ → ℚ) {p0 : ℕ} (chosen : p0∈P)
    (pos : 0<u p0) (small : u p0<1) (lo : ∀ p ∈ P, 0≤u p)
    (top : ∀ p ∈ P, u p≤u p0)
    (threshold : 1≤(u p0)^2+(1-u p0)*(∑ p ∈ P, u p)) :
    ∃ m : Finset ℕ → ℚ, (∀ A ⊆ P, 0≤m A) ∧ m ∅=0 ∧ moment P ∅ m=1 ∧
      (∀ p ∈ P, moment P {p} m=u p) ∧
      ∀ p ∈ P, ∀ q ∈ P, p≠q → moment P {p,q} m=u p*u q := by
  classical
  let v := u p0
  let high := concentrated P u v
  let low := dropEmpty (independent P u)
  obtain ⟨total,one,two⟩ := marginals P u v pos.ne'
  have initial : moment P ∅ (independent P u)=1 := by rw [product_moment _ _ _ (empty_subset _)]; simp
  have strict : 0 < independent P u ∅ := by
    simp only [independent,prod_empty,sdiff_empty,one_mul]
    exact prod_pos fun p hp => sub_pos.mpr ((top p hp).trans_lt small)
  have ltotal : moment P ∅ low<1 := by
    dsimp only [low]
    rw [drop_total,initial]
    linarith
  have htotal : 1≤moment P ∅ high := by
    change 1≤moment P ∅ (concentrated P u v)
    rw [total]
    exact threshold
  obtain ⟨t,ht,hu,norm⟩ := mix_to_unit _ _ ltotal htotal
  let m (A : Finset ℕ) := t*high A+(1-t)*low A
  refine ⟨m,?_,?_,?_,?_,?_⟩
  · intro A hA
    have highPos : 0≤high A := by
      apply add_nonneg
      · exact mul_nonneg (sq_nonneg _) (product_nonneg P A _ hA
          (fun p hp => div_nonneg (lo p hp) pos.le) (fun p hp => (div_le_one pos).mpr (top p hp)))
      · apply mul_nonneg (sub_nonneg.mpr small.le)
        exact sum_nonneg fun p hp => by split_ifs <;> first | exact lo p hp | rfl
    have lowPos : 0≤low A := by
      dsimp only [low,dropEmpty]
      split_ifs
      · exact le_rfl
      · exact product_nonneg P A u hA lo (fun p hp => (top p hp).trans small.le)
    exact add_nonneg (mul_nonneg ht highPos) (mul_nonneg (sub_nonneg.mpr hu) lowPos)
  · simp [m,high,low,v,empty_zero P u chosen pos.ne',dropEmpty]
  · exact (mix_moment P ∅ high low t).trans norm
  · intro p hp
    have eqn : moment P {p} low=u p := by
      dsimp only [low]
      rw [drop_nonempty _ _ (singleton_nonempty _) _,product_moment _ _ _ (singleton_subset_iff.mpr hp)]
      simp
    rw [show moment P {p} m=_ from mix_moment P {p} high low t,eqn]
    dsimp only [high]
    rw [one p hp]
    ring
  · intro p hp q hq ne
    have incl : ({p,q}:Finset ℕ)⊆P := insert_subset hp (singleton_subset_iff.mpr hq)
    have eqn : moment P {p,q} low=u p*u q := by
      dsimp only [low]
      rw [drop_nonempty _ _ (insert_nonempty _ _) _,product_moment _ _ _ incl]
      simp [ne]
    rw [show moment P {p,q} m=_ from mix_moment P {p,q} high low t,eqn]
    dsimp only [high]
    rw [two p hp q hq ne]
    ring

end LoiSansTrou687
#print axioms LoiSansTrou687.possible
