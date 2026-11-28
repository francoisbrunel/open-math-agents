import Mathlib.Tactic

namespace MassePeriodes687
open Finset

/-- The fibers of any map into a finite set partition its domain. -/
private theorem masses {ι α : Type*} [DecidableEq α] (A : Finset ι) (P : Finset α)
    (f : ι → α) (inside : ∀ s ∈ A, f s ∈ P) :
    (∑ h ∈ P, (A.filter fun s => h=f s).card) = A.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  simp
  rw [filter_true_of_mem inside]

/-- Each positive horizontal and signed nonzero vertical displacement
selects a unique nonzero period in the prime field. This computes the
first-moment count exactly without a distributional approximation. -/
theorem first_moment {p : ℕ} [Fact p.Prime] (m : ZMod p) (unit : m≠0)
    (U V : ℕ) (smallU : U<p) (smallV : V<p) :
    let A := Icc 1 U ×ˢ Icc 1 V
    (∑ h ∈ (univ : Finset (ZMod p)).erase 0,
      ((A.filter fun s => h*(m*(s.1 : ZMod p)) = (s.2 : ZMod p)).card +
      (A.filter fun s => h*(m*(s.1 : ZMod p)) = -(s.2 : ZMod p)).card)) = 2*U*V := by
  classical
  let A := Icc 1 U ×ˢ Icc 1 V
  let P := (univ : Finset (ZMod p)).erase 0
  have nonzero (a : ℕ) (pos : 1 ≤ a) (lt : a<p) : (a : ZMod p) ≠ 0 := by
    intro zero
    have dvd := (ZMod.natCast_eq_zero_iff a p).mp zero
    exact lt.not_ge (Nat.le_of_dvd pos dvd)
  have count (g : ℕ → ZMod p) (ng : ∀ v ∈ Icc 1 V, g v ≠ 0) :
      (∑ h ∈ P, (A.filter fun s => h*(m*(s.1 : ZMod p)) = g s.2).card)=A.card := by
    let f (s : ℕ × ℕ) := g s.2 / (m*(s.1 : ZMod p))
    have den (s : ℕ × ℕ) (hs : s ∈ A) : m*(s.1 : ZMod p) ≠ 0 := by
      have bounds := mem_Icc.mp (mem_product.mp hs).1
      exact mul_ne_zero unit (nonzero s.1 bounds.1 (bounds.2.trans_lt smallU))
    calc
      _ = ∑ h ∈ P, (A.filter fun s => h=f s).card := by
        apply sum_congr rfl
        intro h _
        congr 1
        exact filter_congr (fun s hs => (eq_div_iff (den s hs)).symm)
      _ = _ := masses A P f (fun s hs => mem_erase.mpr
        ⟨div_ne_zero (ng s.2 (mem_product.mp hs).2) (den s hs),mem_univ _⟩)
  have pos (v : ℕ) (hv : v ∈ Icc 1 V) : (v : ZMod p) ≠ 0 :=
    nonzero v (mem_Icc.mp hv).1 ((mem_Icc.mp hv).2.trans_lt smallV)
  change (∑ h ∈ P, (_ + _)) = _
  rw [sum_add_distrib,count (fun v => (v:ZMod p)) pos,
    count (fun v => -(v:ZMod p)) (fun v hv => neg_ne_zero.mpr (pos v hv))]
  simp [A]; ring

end MassePeriodes687
#print axioms MassePeriodes687.first_moment
