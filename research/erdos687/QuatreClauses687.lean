import ClauseSigne687

namespace QuatreClauses687

def mixed (a b c : Bool) := a≠b ∨ b≠c

/-- The four clauses of the x=23 palette, in absolute coordinates
4,6,7,11 after dividing the even sites by 2. -/
theorem inconsistent : ∀ a b c d : Bool,
    ¬(mixed a (!b) (!c) ∧ b≠d ∧ a≠(!d) ∧ mixed (!a) b (!c)) := by
  unfold mixed
  decide

theorem pairs_consistent : ∃ a b d : Bool, b≠d ∧ a≠(!d) := by decide

end QuatreClauses687
#print axioms QuatreClauses687.inconsistent
#print axioms QuatreClauses687.pairs_consistent
