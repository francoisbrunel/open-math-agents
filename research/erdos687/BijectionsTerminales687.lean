import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm

namespace BijectionsTerminales687
open Finset
open scoped Classical

/-- When each row can meet at most one target and the number of rows
equals the number of targets, the covering assignments are precisely
the assignments induced by permutations of the target labels. -/
theorem count {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (row : (p : ι) → ι → β p) (sep : ∀ p, Function.Injective (row p)) :
    Fintype.card {v : (p : ι) → β p // ∀ j, ∃ p, v p = row p j} =
      (Fintype.card ι).factorial := by
  classical
  let pack (e : Equiv.Perm ι) : {v : (p : ι) → β p // ∀ j, ∃ p, v p=row p j} :=
    ⟨fun p => row p (e p), fun j => ⟨e.symm j,by simp⟩⟩
  have inject : Function.Injective pack := by
    intro e f h
    ext p
    exact sep p (congrFun (congrArg Subtype.val h) p)
  have onto : Function.Surjective pack := by
    intro v
    choose owner hit using v.property
    have unique : Function.Injective owner := by
      intro j k eqn
      have same := hit j
      rw [eqn] at same
      exact sep _ (same.symm.trans (hit k))
    let e := Equiv.ofBijective owner ((Finite.injective_iff_bijective).mp unique)
    refine ⟨e.symm,Subtype.ext (funext fun p => ?_)⟩
    obtain ⟨j,rfl⟩ := e.surjective p
    change row (e j) (e.symm (e j))=v.val (e j)
    rw [e.symm_apply_apply]
    exact (hit j).symm
  exact (Fintype.card_congr (Equiv.ofBijective pack ⟨inject,onto⟩)).symm.trans
    (Fintype.card_perm)

end BijectionsTerminales687
#print axioms BijectionsTerminales687.count
