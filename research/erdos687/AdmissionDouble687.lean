import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Geometry of the two cutoffs in the reference sieve. The parent has
state r, and an edge labelled x leaves its child at r-x. -/
namespace AdmissionDouble687

noncomputable def cutoff (T h r : ℝ) : ℝ := min ((r-h)/2) (max T (r/3))

theorem admitted {T h r x : ℝ} (ht : h ≤ T) :
    x ≤ cutoff T h r ↔
      (x ≤ T ∧ x+h ≤ r-x) ∨ (T < x ∧ 2*x ≤ r-x) := by
  rw [cutoff, le_min_iff, le_max_iff]
  constructor
  · rintro ⟨small,alt⟩
    by_cases hx : x ≤ T
    · exact Or.inl ⟨hx, by linarith⟩
    · exact Or.inr ⟨lt_of_not_ge hx, by linarith [alt.resolve_left hx]⟩
  · rintro (⟨hx,low⟩ | ⟨hx,high⟩)
    · exact ⟨by linarith, Or.inl hx⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

theorem physical_and_standard {T h r x : ℝ} (ht : h ≤ T)
    (hit : x ≤ cutoff T h r) :
    x+h ≤ r-x ∧ 2*x ≤ r-x+(T-h) := by
  rcases (admitted ht).mp hit with ⟨hx,low⟩ | ⟨hx,high⟩ <;> constructor <;> linarith

theorem cutoff_shift {T h r s δ : ℝ} (pos : 0 ≤ δ) (shift : r ≤ s+2*δ) :
    cutoff T h r ≤ cutoff T h s + δ := by
  unfold cutoff
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem low {T h r : ℝ} (hr : r ≤ 2*T+h) :
    cutoff T h r = (r-h)/2 := by
  exact min_eq_left ((show (r-h)/2 ≤ T by linarith).trans (le_max_left _ _))

theorem plateau {T h r : ℝ} (lo : 2*T+h ≤ r) (hi : r ≤ 3*T) :
    cutoff T h r = T := by
  simp only [cutoff, max_eq_left (by linarith : r/3 ≤ T),
    min_eq_right (by linarith : T ≤ (r-h)/2)]

theorem high {T h r : ℝ} (ht : h ≤ T) (hr : 3*T ≤ r) :
    cutoff T h r = r/3 := by
  simp only [cutoff, max_eq_right (by linarith : T ≤ r/3),
    min_eq_right (by linarith : r/3 ≤ (r-h)/2)]

end AdmissionDouble687
#print axioms AdmissionDouble687.admitted
#print axioms AdmissionDouble687.physical_and_standard
#print axioms AdmissionDouble687.cutoff_shift
