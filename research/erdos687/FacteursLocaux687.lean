import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FacteursLocaux687
open scoped Classical

/-- Admissible colors modulo a prime when a fixed target prime is
marked. The offsets here are the differences from the marked offset. -/
def allowed {F : Type*} [Field F] (offsets : Finset F) (root color : F) : Prop :=
  color ≠ 0 ∧ ∀ h ∈ offsets, root + h*color ≠ 0

theorem scale {F : Type*} [Field F] (offsets : Finset F) {root : F}
    (unit : root ≠ 0) (u : F) : allowed offsets root (root*u) ↔ allowed offsets 1 u := by
  have factor (h : F) : root + h*(root*u) = root*(1+h*u) := by ring
  simp [allowed,factor,unit]

/-- The size of a marked local fiber is the same for every nonzero root. -/
theorem fiber {F : Type*} [Field F] [Fintype F] (offsets : Finset F)
    {root : F} (unit : root ≠ 0) :
    (Finset.univ.filter (fun c : F => allowed offsets root c)).card =
    (Finset.univ.filter (fun u : F => allowed offsets 1 u)).card := by
  classical
  symm
  apply Finset.card_bij (fun u _ => root*u)
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(scale offsets unit u).mpr
      (Finset.mem_filter.mp hu).2⟩
  · intro u _ v _ eqn
    exact mul_left_cancel₀ unit eqn
  · intro c hc
    have restore : root*(c/root)=c := by field_simp
    refine ⟨c/root,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,restore⟩
    apply (scale offsets unit _).mp
    rw [restore]
    exact (Finset.mem_filter.mp hc).2

/-- Two marks may have different offsets. Their numbers of allowed
color pairs multiply, independently of the shared nonzero root. -/
theorem two_marks {F : Type*} [Field F] [Fintype F] (left right : Finset F)
    {root : F} (unit : root ≠ 0) :
    ((Finset.univ.filter (fun p : F => allowed left root p)).product
      (Finset.univ.filter (fun q : F => allowed right root q))).card =
    (Finset.univ.filter (fun p : F => allowed left 1 p)).card *
      (Finset.univ.filter (fun q : F => allowed right 1 q)).card := by
  classical
  rw [Finset.product_eq_sprod, Finset.card_product, fiber left unit, fiber right unit]

end FacteursLocaux687
#print axioms FacteursLocaux687.scale
#print axioms FacteursLocaux687.fiber
#print axioms FacteursLocaux687.two_marks
