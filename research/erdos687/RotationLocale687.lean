import Mathlib.Tactic

namespace RotationLocale687
open Finset

/-- Rotate a stock within a single window. Every target position then
has exactly one shift from each source position. -/
theorem balance {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (S T : Finset G) :
    (∑ u : G, (S.filter fun n => n+u∈T).card)=S.card*T.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _n∈S,T.card := by
      apply sum_congr rfl
      intro n _
      rw [←card_filter]
      let f (u : G) := n+u
      have inj : Function.Injective f := fun _ _ h => add_left_cancel h
      have eqn : (univ.filter fun u => n+u∈T).image f=T := by
        ext k
        constructor
        · intro hk
          obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
          exact (mem_filter.mp hu).2
        · intro hk
          refine mem_image.mpr ⟨-n+k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
          · simpa [←add_assoc] using hk
          · simp [f,←add_assoc]
      calc
        _ = ((univ.filter fun u => n+u∈T).image f).card :=
          (card_image_of_injective _ inj).symm
        _ = T.card := congrArg Finset.card eqn
    _ = _ := by simp

/-- Maximizing over all shared late assignments preserves the one-window
bounded-differences constant. -/
theorem sensitivity {A : Type*} [Fintype A] [Nonempty A] (old new : A → ℝ)
    (c : ℝ) (bound : ∀ a,|old a-new a|≤c) :
    |(univ.image old).max' (univ_nonempty.image old) -
      (univ.image new).max' (univ_nonempty.image new)|≤c := by
  classical
  let O := (univ.image old).max' (univ_nonempty.image old)
  let N := (univ.image new).max' (univ_nonempty.image new)
  obtain ⟨a,_,ea⟩ := mem_image.mp (max'_mem (univ.image old) (univ_nonempty.image old))
  obtain ⟨b,_,eb⟩ := mem_image.mp (max'_mem (univ.image new) (univ_nonempty.image new))
  have na : new a≤N := le_max' _ _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  have ob : old b≤O := le_max' _ _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
  change old a=O at ea
  change new b=N at eb
  change |O-N|≤c
  have ha := (abs_le.mp (bound a)).2
  have hb := (abs_le.mp (bound b)).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end RotationLocale687
#print axioms RotationLocale687.balance
#print axioms RotationLocale687.sensitivity
