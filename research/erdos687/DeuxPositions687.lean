import Mathlib.Data.Nat.ModEq

namespace DeuxPositions687

/-- Which hit bits can one row realize at two arbitrary sites? -/
theorem realizable {p u v : ℕ} (large : 3 ≤ p) (a b : Prop) :
    (∃ r < p, (u % p = r ↔ a) ∧ (v % p = r ↔ b)) ↔
      ((u % p = v % p → (a ↔ b)) ∧ (a → b → u % p = v % p)) := by
  constructor
  · rintro ⟨r, _, left, right⟩
    exact ⟨fun eqn => ⟨fun ha => right.mp (eqn.symm.trans (left.mpr ha)),
      fun hb => left.mp (eqn.trans (right.mpr hb))⟩,
      fun ha hb => (left.mpr ha).trans (right.mpr hb).symm⟩
  · rintro ⟨same, both⟩
    have pos : 0 < p := by omega
    by_cases ha : a
    · refine ⟨u % p, Nat.mod_lt _ pos, by simp [ha], ?_⟩
      exact ⟨fun eqn => (same eqn.symm).mp ha, fun hb => (both ha hb).symm⟩
    · by_cases hb : b
      · refine ⟨v % p, Nat.mod_lt _ pos, ?_, by simp [hb]⟩
        exact ⟨fun eqn => (same eqn).mpr hb, fun yes => both yes hb⟩
      · have spare : ∃ r < p, u % p ≠ r ∧ v % p ≠ r := by
          by_cases z : u % p ≠ 0 ∧ v % p ≠ 0
          · exact ⟨0, pos, z⟩
          by_cases o : u % p ≠ 1 ∧ v % p ≠ 1
          · exact ⟨1, by omega, o⟩
          exact ⟨2, by omega, by omega, by omega⟩
        obtain ⟨r, hr, left, right⟩ := spare
        exact ⟨r, hr, by simp [left, ha], by simp [right, hb]⟩

end DeuxPositions687

#print axioms DeuxPositions687.realizable
