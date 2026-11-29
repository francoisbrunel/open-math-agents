import Mathlib.Tactic

namespace ClauseSigne687

/-- The two available literals must have opposite values in order
to cover both the positive and negative copy of the site. -/
theorem pair_rule (s t a b : Bool) :
    ((s ^^ a) ≠ (t ^^ b)) ↔ (s ^^ t) = !(a ^^ b) := by
  cases s <;> cases t <;> cases a <;> cases b <;> decide

inductive Walk {V : Type*} (E : V → V → Bool → Prop) : V → V → Bool → Prop
  | nil (v : V) : Walk E v v false
  | step {u v w : V} {a b : Bool} :
    Walk E u v a → E v w b → Walk E u w (a ^^ b)

theorem parity {V : Type*} {E : V → V → Bool → Prop} (s : V → Bool)
    (valid : ∀ v w b, E v w b → (s v ^^ s w)=b)
    {v w : V} {b : Bool} (walk : Walk E v w b) : (s v ^^ s w)=b := by
  induction walk with
  | nil => cases s v <;> rfl
  | @step j k a d _ edge ih =>
    rw [← ih,← valid j k d edge]
    cases s v <;> cases s j <;> cases s k <;> rfl

theorem obstruction {V : Type*} {E : V → V → Bool → Prop}
    {v : V} (cycle : Walk E v v true) :
    ¬ ∃ s : V → Bool, ∀ i j b, E i j b → (s i ^^ s j)=b := by
  rintro ⟨s,valid⟩
  have h := parity s valid cycle
  cases e : s v <;> simp [e] at h

end ClauseSigne687

#print axioms ClauseSigne687.pair_rule
#print axioms ClauseSigne687.parity
#print axioms ClauseSigne687.obstruction
