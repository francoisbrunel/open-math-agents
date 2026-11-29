import AppariementPondere687

namespace CentresSepares687
open Finset

/-- A bound on the total number of conflicting ordered pairs, including
the diagonal, supplies a large family of mutually compatible centers. -/
theorem from_pairs {ι : Type*} (E : Finset ι) (conf : ι → ι → Prop)
    [DecidableRel conf] (refl : ∀ e, conf e e) (sym : ∀ {e f}, conf e f → conf f e)
    (D : ℕ) (pos : 0 < D)
    (budget : 2 * (∑ e ∈ E, (E.filter (conf e)).card) ≤ D * E.card) :
    ∃ M ⊆ E, (M : Set ι).Pairwise (fun e f => ¬conf e f) ∧ E.card ≤ 2 * M.card * D := by
  classical
  let deg (e : ι) := (E.filter (conf e)).card
  let heavy := E.filter fun e => D < deg e
  let light := E \ heavy
  have sub : heavy ⊆ E := filter_subset .. 
  have charge : heavy.card*D ≤ ∑ e ∈ E, deg e := by
    calc
      _ = ∑ _e ∈ heavy, D := by simp
      _ ≤ ∑ e ∈ heavy, deg e := sum_le_sum fun e he => (mem_filter.mp he).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  have half : 2*heavy.card ≤ E.card := by
    apply Nat.le_of_mul_le_mul_right (c := D) _ pos
    calc
      2*heavy.card*D = 2*(heavy.card*D) := Nat.mul_assoc ..
      _ ≤ 2*∑ e ∈ E, deg e := Nat.mul_le_mul_left _ charge
      _ ≤ E.card*D := by simpa [deg,Nat.mul_comm D] using budget
  have cap (e : ι) (he : e ∈ light) : (∑ _f ∈ light with conf e _f, (1:ℝ)) ≤ D := by
    obtain ⟨hE,hout⟩ := mem_sdiff.mp he
    have limit : deg e ≤ D := Nat.le_of_not_gt (fun h => hout (mem_filter.mpr ⟨hE,h⟩))
    have inc : light.filter (conf e) ⊆ E.filter (conf e) := filter_subset_filter _ sdiff_subset
    simpa using (show ((light.filter (conf e)).card:ℝ) ≤ D by
      exact_mod_cast (card_le_card inc).trans limit)
  obtain ⟨M,hM,sep,size⟩ := AppariementPondere687.pack light conf refl sym (fun _ => 1)
    D (fun _ _ => by norm_num) cap
  have packed : light.card ≤ M.card*D := by exact_mod_cast (by simpa using size :
    (light.card:ℝ) ≤ M.card*(D:ℝ))
  have balance : light.card = E.card-heavy.card := card_sdiff_of_subset sub
  exact ⟨M,hM.trans sdiff_subset,sep,by rw [Nat.mul_assoc]; omega⟩

end CentresSepares687
#print axioms CentresSepares687.from_pairs
