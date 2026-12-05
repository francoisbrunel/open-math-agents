import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

namespace SondesVoisines687
open Finset

/-- In a short cluster surviving the small rows, different sites
need different owners. At most two owners are either probe factor. -/
theorem outside_factors (I : Finset ℕ) (owner a : ℕ → ℕ) (p q z : ℕ)
    (hit : ∀ n ∈ I, n % owner n = a (owner n) % owner n)
    (large : ∀ n ∈ I, z < owner n)
    (short : ∀ n ∈ I, ∀ m ∈ I, n ≤ m + z) :
    I.card ≤ ((I.image owner) \ {p,q}).card + 2 := by
  classical
  have inj : Set.InjOn owner (I : Set ℕ) := by
    intro n hn m hm same
    have eqn : Nat.ModEq (owner n) n m := by
      have h := hit m hm
      rw [←same] at h
      exact (hit n hn).trans h.symm
    have pn := large n hn
    have a1 := short n hn m hm
    have a2 := short m hm n hn
    exact le_antisymm (eqn.le_of_lt_add (by omega)) (eqn.symm.le_of_lt_add (by omega))
  have two : (({p,q} : Finset ℕ)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have bound := card_le_card (show I.image owner ⊆ ((I.image owner) \ {p,q}) ∪ {p,q} by
    intro v hv
    by_cases h : v ∈ ({p,q} : Finset ℕ)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
  rw [←card_image_of_injOn inj]
  exact bound.trans ((card_union_le _ _).trans (Nat.add_le_add_left two _))

end SondesVoisines687
#print axioms SondesVoisines687.outside_factors
