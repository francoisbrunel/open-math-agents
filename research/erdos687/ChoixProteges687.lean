import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Distribution687

abbrev Assignment (P : Finset ℕ) := (p : ↥P) → Fin p.val

noncomputable def misses (P S : Finset ℕ) (a : Assignment P) : Finset ℕ := by
  classical
  exact S.filter fun n => ∀ p, n%p.val≠(a p).val

noncomputable def allowed (T : Finset ℕ) (p : ℕ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun r => ∀ n ∈ T, n%p≠r.val

noncomputable def choices (P T : Finset ℕ) : Finset (Assignment P) := by
  classical
  exact Finset.univ.filter fun a => ∀ p, a p ∈ allowed T p.val

/-- Avoidance constraints factor exactly over all the moduli. -/
theorem avoidance (P T : Finset ℕ) :
    (choices P T).card = ∏ p ∈ P, (allowed T p).card := by
  classical
  let e : ↥(choices P T) ≃ ((p : ↥P) → ↥(allowed T p.val)) := {
    toFun := fun a p => ⟨a.val p,(Finset.mem_filter.mp a.property).2 p⟩
    invFun := fun b => ⟨fun p => (b p).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p => (b p).property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    _ = ∏ p : ↥P, (allowed T p.val).card := by
      simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_congr e
    _ = _ := Finset.prod_coe_sort P (fun p => (allowed T p).card)

theorem allowed_card (T : Finset ℕ) {p : ℕ} (pp : 0<p) :
    (allowed T p).card = p-(T.image (fun n => n%p)).card := by
  classical
  let R := T.image (fun n => (⟨n%p,Nat.mod_lt n pp⟩ : Fin p))
  have eq : allowed T p = Finset.univ \ R := by
    ext r
    simp [allowed,R,Fin.ext_iff]
  have embed : R.image Fin.val = T.image (fun n => n%p) := by simp [R,Finset.image_image,Function.comp_def]
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    ← embed,Finset.card_image_of_injective _ Fin.val_injective]

end Distribution687
#print axioms Distribution687.avoidance
