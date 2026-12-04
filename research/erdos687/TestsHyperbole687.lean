import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

namespace TestsHyperbole687
open Finset

/-- In the nonzero residue group, excluding one nonzero product
removes one possible second coordinate for every first coordinate. -/
theorem allowed_products {G : Type*} [Group G] [Fintype G] [DecidableEq G] (b : G) :
    Fintype.card {v : G × G // v.1*v.2 ≠ b} = Fintype.card G*(Fintype.card G-1) := by
  let e : {v : G × G // v.1*v.2 ≠ b} ≃ G × {t : G // t ≠ b} :=
    { toFun := fun v => (v.val.1, ⟨v.val.1*v.val.2,v.property⟩)
      invFun := fun t => ⟨(t.1,t.1⁻¹*t.2.val),by simpa using t.2.property⟩
      left_inv := by intro v; apply Subtype.ext; simp
      right_inv := by intro t; apply Prod.ext <;> simp }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_subtype_compl]
  simp

/-- In a short menu of shifts each prime has at most one aligned
shift. Off that shift, a uniform row bound suffices. The test sets
can overlap, and each counts only its own surviving sites. -/
theorem menu (C P : Finset ℕ) (surv : ℕ → Finset ℕ) (w : ℕ → ℕ)
    (row : ℕ → ℕ → Finset ℕ) (free special : ℕ → ℕ)
    (heavy : ℕ → ℕ)
    (cover : ∀ c∈C, surv c ⊆ P.biUnion (row c))
    (cap : ∀ c∈C, ∀ p∈P, w c*(row c p).card ≤ free p + if c=heavy p then special p else 0) :
    (∑ c ∈ C, w c*(surv c).card) ≤ C.card*(∑ p ∈ P, free p) + ∑ p ∈ P, special p := by
  classical
  have localBound (c) (hc : c∈C) :
      w c*(surv c).card ≤ ∑ p ∈ P, (free p + if c=heavy p then special p else 0) := by
    calc
      _ ≤ w c*(∑ p ∈ P, (row c p).card) :=
        Nat.mul_le_mul_left _ ((card_le_card (cover c hc)).trans card_biUnion_le)
      _ = ∑ p ∈ P, w c*(row c p).card := mul_sum ..
      _ ≤ _ := sum_le_sum (cap c hc)
  have one (p : ℕ) : (∑ c ∈ C, if c=heavy p then special p else 0) ≤ special p := by
    rw [sum_ite_eq' C (heavy p) (fun _ => special p)]
    split <;> simp
  calc
    _ ≤ _ := sum_le_sum localBound
    _ = C.card*(∑ p ∈ P, free p) + ∑ p ∈ P, ∑ c ∈ C, if c=heavy p then special p else 0 := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (s:=C) (t:=P) (f:=fun c p => if c=heavy p then special p else 0)]
      simp
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum (fun p _ => one p)) _

/-- Clear denominators in the positive rational shift weights.
With at least L shifts the two terminal budgets leave at most
2/L of the weighted initial tests, given the analytic input bounds. -/
theorem fraction (C : Finset ℕ) (before after : ℕ → ℕ)
    (L M ordinary aligned : ℕ) (many : L ≤ C.card)
    (initial : ∀ c∈C, M ≤ before c)
    (terminal : (∑ c ∈ C, after c) ≤ C.card*ordinary+aligned)
    (small : L*ordinary ≤ M) (exceptional : aligned ≤ M) :
    L*(∑ c ∈ C, after c) ≤ 2*(∑ c ∈ C, before c) := by
  have enough : C.card*M ≤ ∑ c ∈ C, before c := by
    simpa using sum_le_sum initial
  calc
    _ ≤ L*(C.card*ordinary+aligned) := Nat.mul_le_mul_left _ terminal
    _ = C.card*(L*ordinary)+L*aligned := by rw [Nat.mul_add]; ac_rfl
    _ ≤ C.card*M+C.card*M := Nat.add_le_add (Nat.mul_le_mul_left _ small)
      (Nat.mul_le_mul many exceptional)
    _ ≤ _ := by omega

end TestsHyperbole687
#print axioms TestsHyperbole687.allowed_products
#print axioms TestsHyperbole687.menu
#print axioms TestsHyperbole687.fraction
