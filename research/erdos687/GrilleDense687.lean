import Mathlib.Tactic

namespace GrilleDense687
open Finset

/-- Averaging translates retains the density of the marked sites, up
to the enlargement of the containing interval. Offsets can repeat. -/
theorem translate (S T : Finset ℕ) (I J : Finset ℕ) (d : ℕ → ℕ → ℕ)
    (cover : ∀ n∈S, ∀ i∈I, ∀ j∈J,n+d i j∈T) (threshold : ℕ)
    (mass : threshold*T.card<S.card*I.card*J.card) :
    ∃ t∈T, threshold<∑ j∈J,(I.filter fun i => t∈S.image (fun n => n+d i j)).card := by
  classical
  have count {i j : ℕ} (hi : i∈I) (hj : j∈J) :
      (∑ t∈T, if t∈S.image (fun n => n+d i j) then 1 else 0)=S.card := by
    have sub : S.image (fun n => n+d i j)⊆T := by
      intro t ht
      obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
      exact cover n hn i hi j hj
    rw [←card_filter]
    have eqn : (T.filter fun t => t∈S.image (fun n => n+d i j))=S.image (fun n => n+d i j) := by
      ext t; simp; exact fun n hn eqn => by subst t; exact cover n hn i hi j hj
    rw [eqn,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  have total : (∑ t∈T, ∑ j∈J,(I.filter fun i => t∈S.image (fun n => n+d i j)).card)
      =S.card*I.card*J.card := by
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl (g:=fun _ => I.card*S.card) ?_) (by simp [mul_comm,mul_left_comm])
    intro j hj
    simp only [card_filter]
    rw [sum_comm]
    exact (sum_congr rfl (fun i hi => count hi hj)).trans (by simp)
  by_contra! no
  have le := sum_le_sum (s:=T) (g:=fun _ => threshold) no
  rw [total] at le
  simpa [Nat.mul_comm] using (not_le_of_gt mass (by simpa [Nat.mul_comm] using le))

def common (J : Finset ℕ) (column : ℕ → Finset ℕ) (a b : ℕ) :=
  J.filter fun j => a∈column j ∧ b∈column j

/-- A dense array supplies two distinct rows with more than B common
columns. The strict inequality includes the entire diagonal term. -/
theorem common_columns (I J : Finset ℕ) (column : ℕ → Finset ℕ)
    (inside : ∀ j∈J,column j⊆I) (B : ℕ)
    (dense : J.card*((∑ j∈J,(column j).card)+I.offDiag.card*B)<
      (∑ j∈J,(column j).card)^2) :
    ∃ e∈I.offDiag,B<(common J column e.1 e.2).card := by
  classical
  have per (j : ℕ) (hj : j∈J) :
      (I.offDiag.filter fun e => e.1∈column j ∧ e.2∈column j)=(column j).offDiag := by
    ext e
    simp only [mem_filter,mem_offDiag]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩,fun h => ⟨⟨inside j hj h.1,inside j hj h.2.1,h.2.2⟩,h.1,h.2.1⟩⟩
  have double :
      (∑ e∈I.offDiag,(common J column e.1 e.2).card)=∑ j∈J,(column j).offDiag.card := by
    simp only [common,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => by rw [←card_filter,per j hj])
  have diag (j : ℕ) : (column j).card^2=(column j).card+(column j).offDiag.card := by
    rw [offDiag_card]
    have bound : (column j).card≤(column j).card*(column j).card := Nat.le_mul_self _
    rw [pow_two]
    omega
  have sq : (∑ j∈J,(column j).card)^2≤J.card*∑ j∈J,(column j).card^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℕ)) (fun j => (column j).card)
  by_contra! no
  have le := sum_le_sum (s:=I.offDiag) (g:=fun _ => B) no
  rw [double] at le
  simp only [sum_const,nsmul_eq_mul] at le
  simp only [diag,sum_add_distrib] at sq
  exact (not_le_of_gt dense) (sq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)))

end GrilleDense687
#print axioms GrilleDense687.translate
#print axioms GrilleDense687.common_columns
