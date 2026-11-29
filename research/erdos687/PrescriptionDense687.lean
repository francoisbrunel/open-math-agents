import ReparationProtegee687

namespace PrescriptionDense687
open Finset ReparationProtegee687

/-- The protected sites already consume that many positions in the early
survivor stock. Counting the full stock cancels their reserve exclusion
cost even if the protected set is large. -/
theorem prescribe (I D P Q : Finset ℕ) (a : ℕ → ℕ) (sub : Q⊆P) (sites : D⊆I)
    (kept : ∀ p∈P\Q, ∀ d∈D,d%p≠a p%p)
    (safe : ∀ p∈Q, ∃ r : ℕ, ∀ d∈D,d%p≠r%p)
    (one : ∀ n∈outside I D (P\Q) a, ∀ d∈D, (Q.filter fun p => n%p=d%p).card≤1)
    (stock : (I.filter fun n => ∀ p∈P\Q,n%p≠a p%p).card≤Q.card) :
    ∃ b : ℕ → ℕ, ∀ n∈I,(∀ p∈P,n%p≠b p%p) ↔ n∈D := by
  classical
  apply exact_survivors I D P Q a sub kept safe one
  let S := I.filter fun n => ∀ p∈P\Q,n%p≠a p%p
  have inc : D⊆S := fun n hn => mem_filter.mpr ⟨sites hn,fun p hp => kept p hp n hn⟩
  have eqn : outside I D (P\Q) a=S\D := by
    ext n
    simp only [outside,S,mem_filter,mem_sdiff]
    tauto
  rw [eqn,card_sdiff_add_card_eq_card inc]
  exact stock

end PrescriptionDense687
#print axioms PrescriptionDense687.prescribe
