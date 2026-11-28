import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod

/-! Local prime configurations are invariant under simultaneous
scaling by a unit. Every admissible nonzero marked value has the
same frequency, even at a prime dividing an offset difference. -/
namespace MarquesLocales687

theorem equicard {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq G] (mark : V → G)
    (scale : ∀ g v, mark (g • v)=g*mark v) (a b : G) :
    (Finset.univ.filter (fun v => mark v=a)).card =
    (Finset.univ.filter (fun v => mark v=b)).card := by
  classical
  let g := b*a⁻¹
  have ha : g*a=b := by simp [g,mul_assoc]
  have hb : g⁻¹*b=a := by rw [← ha,inv_mul_cancel_left]
  apply Finset.card_bij (fun v _ => g • v)
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [scale,(Finset.mem_filter.mp hv).2,ha]⟩
  · intro v _ w _ h
    simpa only [inv_smul_smul] using congrArg (fun z => g⁻¹ • z) h
  · intro w hw
    refine ⟨g⁻¹ • w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,smul_inv_smul g w⟩
    rw [scale,(Finset.mem_filter.mp hw).2,hb]

end MarquesLocales687
#print axioms MarquesLocales687.equicard
