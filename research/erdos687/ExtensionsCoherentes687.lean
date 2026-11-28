import Mathlib.Tactic

namespace ExtensionsCoherentes687

/-- Freeze the previous congruences at each successful extension and
fill in the unedited gap using the reference. A single infinite vector
then realizes all finite covers and may differ only in the edit bands. -/
theorem assemble (x u : ℕ → ℕ) (a : ℕ → ℕ)
    (gap : ∀ j, x j ≤ u j) (grow : ∀ j, u j < x (j+1))
    (good : ℕ → (ℕ → ℕ) → Prop)
    (locality : ∀ j f g, (∀ p ≤ x (j+1), f p = g p) → good j f → good j g)
    (extend : ∀ (j : ℕ) (f : ℕ → ℕ), ∃ g : ℕ → ℕ, (∀ p ≤ x j, g p = f p) ∧
      (∀ p, x j < p → p ≤ u j → g p = a p) ∧ good j g) :
    ∃ b : ℕ → ℕ, (∀ j, good j b) ∧
      ∀ p, b p ≠ a p → ∃ j, u j < p ∧ p ≤ x (j+1) := by
  classical
  choose next hn hgap hgood using extend
  let profiles : ℕ → ℕ → ℕ := Nat.rec a next
  have step : ∀ j p, p ≤ x j → profiles (j+1) p = profiles j p := by
    intro j p hp
    exact hn j (profiles j) p hp
  have mono : Monotone x :=
    monotone_nat_of_le_succ fun j => (gap j).trans (grow j).le
  have major (j : ℕ) : j ≤ x j := by
    induction j with
    | zero => omega
    | succ j ih => have := (gap j).trans_lt (grow j); omega
  have stable {j k : ℕ} (jk : j ≤ k) (p : ℕ) (hp : p ≤ x j) :
      profiles k p = profiles j p := by
    induction k, jk using Nat.le_induction with
    | base => rfl
    | succ k jk ih => exact (step k p (hp.trans (mono jk))).trans ih
  let b (p : ℕ) := profiles p p
  have agrees (j p : ℕ) (hp : p ≤ x j) : profiles j p = b p := by
    rcases le_total j p with h | h
    · exact (stable h p hp).symm
    · exact stable h p (major p)
  refine ⟨b,fun j => locality j (profiles (j+1)) b (agrees (j+1)) (hgood j (profiles j)),?_⟩
  intro p diff
  have origin (j : ℕ) (hp : p ≤ x j) (hd : profiles j p ≠ a p) :
      ∃ i, u i < p ∧ p ≤ x (i+1) := by
    induction j with
    | zero => exact (hd rfl).elim
    | succ j ih =>
      by_cases old : p ≤ x j
      · exact ih old (fun h => hd ((step j p old).trans h))
      · exact ⟨j,lt_of_not_ge (fun h => hd (hgap j (profiles j) p (lt_of_not_ge old) h)),hp⟩
  exact origin p (major p) diff

end ExtensionsCoherentes687
#print axioms ExtensionsCoherentes687.assemble
