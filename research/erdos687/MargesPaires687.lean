import Mathlib.Tactic

namespace MargesPaires687
open Finset

def moment (P T : Finset ℕ) (mass : Finset ℕ → ℚ) :=
  ∑ A ∈ P.powerset.filter (fun A => T⊆A), mass A

def independent (P : Finset ℕ) (u : ℕ → ℚ) (A : Finset ℕ) :=
  (∏ p ∈ A, u p) * ∏ p ∈ P \ A, (1-u p)

theorem product_moment (P T : Finset ℕ) (u : ℕ → ℚ) (sub : T⊆P) :
    moment P T (independent P u)=∏ p ∈ T, u p := by
  classical
  let g (p : ℕ) := if p∈T then 0 else 1-u p
  have factors : (∏ p ∈ P, (u p+g p))=∏ p ∈ T, u p := by
    have point (p : ℕ) : u p+g p=(if p∈T then u p else 1) := by
      by_cases h : p∈T <;> simp [g,h]
    simp_rw [point]
    rw [←prod_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [←factors,prod_add,moment,sum_filter]
  apply sum_congr rfl
  intro A hA
  by_cases includes : T⊆A
  · rw [if_pos includes,independent]
    congr 1
    apply prod_congr rfl
    intro p hp
    have out : p∉T := fun h => (mem_sdiff.mp hp).2 (includes h)
    simp [g,out]
  · obtain ⟨p,hp,ha⟩ := not_subset.mp includes
    have zero : (∏ q ∈ P \ A, g q)=0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨sub hp,ha⟩) (by simp [g,hp])
    rw [if_neg includes,zero,mul_zero]

def singletonMass (P : Finset ℕ) (u : ℕ → ℚ) (A : Finset ℕ) :=
  ∑ p ∈ P, if A={p} then u p else 0

theorem singleton_moment (P T : Finset ℕ) (u : ℕ → ℚ) :
    moment P T (singletonMass P u) = ∑ p ∈ P, if T⊆{p} then u p else 0 := by
  classical
  unfold moment singletonMass
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  simp [Finset.sum_ite_eq',hp]

def concentrated (P : Finset ℕ) (u : ℕ → ℚ) (b : ℚ) (A : Finset ℕ) :=
  b^2*independent P (fun p => u p/b) A + (1-b)*singletonMass P u A

theorem concentrated_moment (P T : Finset ℕ) (u : ℕ → ℚ) (b : ℚ) (sub : T⊆P) :
    moment P T (concentrated P u b)=
    b^2*(∏ p ∈ T, u p/b)+(1-b)*(∑ p ∈ P, if T⊆{p} then u p else 0) := by
  have eqn : moment P T (concentrated P u b)=
      b^2*moment P T (independent P (fun p => u p/b))+(1-b)*moment P T (singletonMass P u) := by
    simp only [concentrated,moment,sum_add_distrib,mul_sum]
  rw [eqn,product_moment _ _ _ sub,singleton_moment]

theorem marginals (P : Finset ℕ) (u : ℕ → ℚ) (b : ℚ) (hb : b ≠ 0) :
    moment P ∅ (concentrated P u b)=b^2+(1-b)*(∑ p ∈ P,u p) ∧
    (∀ p ∈ P, moment P {p} (concentrated P u b)=u p) ∧
    ∀ p ∈ P, ∀ q ∈ P, p≠q → moment P {p,q} (concentrated P u b)=u p*u q := by
  constructor
  · rw [concentrated_moment _ _ _ _ (empty_subset _)]
    simp
  constructor
  · intro p hp
    rw [concentrated_moment _ _ _ _ (singleton_subset_iff.mpr hp)]
    simp [hp]
    <;> field_simp
    <;> ring
  · intro p hp q hq ne
    have sub : ({p,q}:Finset ℕ)⊆P := insert_subset hp (singleton_subset_iff.mpr hq)
    have impossible (s : ℕ) : ¬({p,q}:Finset ℕ)⊆{s} := by
      intro h
      have a := h (show p∈({p,q}:Finset ℕ) by simp)
      have c := h (show q∈({p,q}:Finset ℕ) by simp)
      simp at a c
      exact ne (a.trans c.symm)
    rw [concentrated_moment _ _ _ _ sub]
    simp [ne,impossible]
    <;> field_simp
    <;> ring

theorem empty_zero (P : Finset ℕ) (u : ℕ → ℚ) {p : ℕ} (hp : p∈P) (pos : u p≠0) :
    concentrated P u (u p) ∅=0 := by
  have zero : (∏ q ∈ P, (1-u q/u p))=0 := prod_eq_zero hp (by simp [pos])
  simp [concentrated,independent,singletonMass,zero]

def dropEmpty (m : Finset ℕ → ℚ) (A : Finset ℕ) := if A=∅ then 0 else m A

theorem drop_nonempty (P T : Finset ℕ) (non : T.Nonempty) (m : Finset ℕ → ℚ) :
    moment P T (dropEmpty m)=moment P T m := by
  apply sum_congr rfl
  intro A hA
  have incl := (mem_filter.mp hA).2
  exact if_neg (non.mono incl).ne_empty

theorem drop_total (P : Finset ℕ) (m : Finset ℕ → ℚ) :
    moment P ∅ (dropEmpty m) = moment P ∅ m-m ∅ := by
  simp only [moment,empty_subset,filter_true]
  have zero : (∅:Finset ℕ)∈P.powerset := mem_powerset.mpr (empty_subset _)
  rw [← P.powerset.sum_erase_add m zero,← P.powerset.sum_erase_add (dropEmpty m) zero]
  simp only [dropEmpty,ite_true,add_zero,add_sub_cancel_right]
  apply sum_congr rfl
  intro A hA
  exact if_neg (mem_erase.mp hA).1

theorem mix_moment (P T : Finset ℕ) (u v : Finset ℕ → ℚ) (r : ℚ) :
    moment P T (fun A => r*u A+(1-r)*v A)=r*moment P T u+(1-r)*moment P T v := by
  simp only [moment,sum_add_distrib,mul_sum]

theorem mix_to_unit (a b : ℚ) (lo : a<1) (hi : 1≤b) :
    ∃ r : ℚ, 0≤r ∧ r≤1 ∧ r*b+(1-r)*a=1 := by
  have pos : 0<b-a := by linarith
  refine ⟨(1-a)/(b-a),div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith),?_⟩
  field_simp
  <;> ring

end MargesPaires687
#print axioms MargesPaires687.product_moment
#print axioms MargesPaires687.marginals
#print axioms MargesPaires687.empty_zero
#print axioms MargesPaires687.drop_total
#print axioms MargesPaires687.mix_to_unit
