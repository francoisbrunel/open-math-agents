import DirectionsBlocs687

namespace FibreBlocExacte687
open Finset

def fiber (K W M p a : ℤ) : Finset (ℤ × ℤ) :=
  (Ico 0 K ×ˢ Ico 0 W).filter fun s => M*s.1+s.2 ≡ a [ZMOD p]

def steps (K W M p : ℤ) : Finset (ℤ × ℤ) :=
  (Ico 1 K ×ˢ Ioo (-W) W).filter fun s => p ∣ M*s.1+s.2

private theorem in_fiber {K W M p a : ℤ} {s : ℤ × ℤ} :
    s ∈ fiber K W M p a ↔
    (0≤s.1 ∧ s.1<K) ∧ (0≤s.2 ∧ s.2<W) ∧ M*s.1+s.2 ≡ a [ZMOD p] := by
  simp [fiber,and_assoc]

private theorem in_steps {K W M p : ℤ} {s : ℤ × ℤ} :
    s ∈ steps K W M p ↔
    (1≤s.1 ∧ s.1<K) ∧ (-W<s.2 ∧ s.2<W) ∧ p ∣ M*s.1+s.2 := by
  simp [steps,and_assoc]

/-- Subtract the lowest hit. All other hits give distinct positive
short displacements. The bound is independent of the chosen residue. -/
theorem upper {K W M p : ℤ} (wp : W ≤ p) (a : ℤ) :
    (fiber K W M p a).card ≤ (steps K W M p).card+1 := by
  classical
  let A := fiber K W M p a
  by_cases live : A.Nonempty
  · obtain ⟨o,ho,low⟩ := A.exists_min_image Prod.fst live
    obtain ⟨oj,orr,oc⟩ := in_fiber.mp ho
    let f (s : ℤ × ℤ) := (s.1-o.1,s.2-o.2)
    have inside : ∀ s ∈ A.erase o, f s ∈ steps K W M p := by
      intro s hs
      obtain ⟨ne,member⟩ := mem_erase.mp hs
      obtain ⟨sj,sr,sc⟩ := in_fiber.mp member
      have ordered := low s member
      have strict : o.1 < s.1 := by
        apply lt_of_le_of_ne ordered
        intro eqn
        have eqr : o.2 ≡ s.2 [ZMOD p] := by
          have both := oc.trans sc.symm
          rw [eqn] at both
          exact both.add_left_cancel' _
        have r : o.2=s.2 := by
          simpa only [Int.ModEq,Int.emod_eq_of_lt orr.1 (orr.2.trans_le wp),
            Int.emod_eq_of_lt sr.1 (sr.2.trans_le wp)] using eqr
        exact ne (Prod.ext eqn r).symm
      apply in_steps.mpr
      exact ⟨⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,
        ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,
        DirectionsBlocs687.displacement (oc.trans sc.symm)⟩
    have inj : Function.Injective f := by
      intro i j h
      apply Prod.ext
      · exact sub_left_inj.mp (congrArg Prod.fst h : i.1-o.1=j.1-o.1)
      · exact sub_left_inj.mp (congrArg Prod.snd h : i.2-o.2=j.2-o.2)
    have bound := card_le_card_of_injOn f inside inj.injOn
    change A.card ≤ _
    have := card_erase_add_one ho
    omega
  · have empty := not_nonempty_iff_eq_empty.mp live
    change A.card ≤ _
    simp [empty]

/-- Parallel short displacements point into one half of the window.
Placing the origin at the corresponding end realizes all of them
and the origin itself with a single residue class. -/
theorem attained {K W M p : ℤ} (kpos : 0<K) (wpos : 0<W) (size : 2*K*W<p) :
    ∃ a, (fiber K W M p a).card = (steps K W M p).card+1 := by
  classical
  let S := steps K W M p
  have wp : W≤p := by nlinarith [mul_nonneg (show 0≤K-1 by omega) wpos.le]
  have dir : (∀ s ∈ S, 0≤s.2) ∨ ∀ s ∈ S, s.2≤0 := by
    by_cases h : ∀ s ∈ S, 0≤s.2
    · exact Or.inl h
    · push Not at h
      obtain ⟨s,hs,neg⟩ := h
      obtain ⟨su,sv,sd⟩ := in_steps.mp hs
      right
      intro q hq
      obtain ⟨qu,qv,qd⟩ := in_steps.mp hq
      have det := DirectionsBlocs687.parallel sd qd
        (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩)
        (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩) size
      by_contra! pos
      have l := mul_pos (show 0<s.1 by omega) pos
      have r := mul_neg_of_pos_of_neg (show 0<q.1 by omega) neg
      linarith
  obtain ⟨a,aa,fit⟩ : ∃ a : ℤ, (0≤a ∧ a<W) ∧ ∀ s ∈ S, 0≤a+s.2 ∧ a+s.2<W := by
    rcases dir with up | down
    · refine ⟨0,⟨le_rfl,wpos⟩,?_⟩
      intro s hs
      simpa using And.intro (up s hs) (in_steps.mp hs).2.1.2
    · refine ⟨W-1,⟨by omega,by omega⟩,?_⟩
      intro s hs
      have := (in_steps.mp hs).2.1.1
      have := down s hs
      constructor <;> omega
  let f (s : ℤ × ℤ) := (s.1,a+s.2)
  have inside : insert (0,a) (S.image f) ⊆ fiber K W M p a := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hi
    · exact in_fiber.mpr ⟨⟨le_rfl,kpos⟩,aa,by simp⟩
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      obtain ⟨su,_,sd⟩ := in_steps.mp hs
      apply in_fiber.mpr
      refine ⟨⟨by dsimp [f]; omega,su.2⟩,fit s hs,?_⟩
      apply Int.modEq_iff_dvd.mpr
      have := dvd_neg.mpr sd
      convert this using 1 <;> dsimp [f] <;> ring
  have inject : Function.Injective f := by
    intro s q h
    have first : (f s).1 = (f q).1 := congrArg Prod.fst h
    exact Prod.ext first (add_left_cancel (congrArg Prod.snd h : a+s.2=a+q.2))
  have missing : (0,a) ∉ S.image f := by
    intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    have : s.1=0 := congrArg Prod.fst e
    have := (in_steps.mp hs).1.1
    omega
  have bound := card_le_card inside
  rw [card_insert_of_notMem missing,card_image_of_injective _ inject] at bound
  exact ⟨a,(upper wp a).antisymm bound⟩

end FibreBlocExacte687
#print axioms FibreBlocExacte687.upper
#print axioms FibreBlocExacte687.attained
