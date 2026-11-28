import JensenEntier687
import Mathlib.Data.Finset.Powerset

namespace MotifsFenetres687
open Finset

/-- Count one copy once in each of the windows containing all its points. -/
theorem copies {α ι : Type*} [DecidableEq α] (S : Finset α) (C : Finset ι)
    (F : ι → Finset α) (k : ℕ) (inside : ∀ w ∈ C, F w ⊆ S) :
    ∑ w ∈ C, (F w).card.choose k =
      ∑ D ∈ S.powersetCard k, (C.filter fun w => D ⊆ F w).card := by
  classical
  have fits (w : ι) (hw : w ∈ C) :
      (S.powersetCard k).filter (fun D => D ⊆ F w) = (F w).powersetCard k := by
    ext D
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (inside w hw),h.2⟩,h.1⟩⟩
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [← card_filter,fits w hw,card_powersetCard]

/-- The exact integer moment lower bound transferred to the window
multiplicities of the actual k-point subsets. -/
theorem necessary {α ι : Type*} [DecidableEq α] (S : Finset α) (C : Finset ι)
    (F : ι → Finset α) (m r k : ℕ) (inside : ∀ w ∈ C, F w ⊆ S)
    (load : ∑ w ∈ C, (F w).card = C.card*m+r) :
    C.card*m.choose (k+1) + r*m.choose k ≤
      ∑ D ∈ S.powersetCard (k+1), (C.filter fun w => D ⊆ F w).card := by
  rw [← copies S C F (k+1) inside]
  exact JensenEntier687.factorial_moment C (fun w => (F w).card) m r k load

end MotifsFenetres687
#print axioms MotifsFenetres687.necessary
