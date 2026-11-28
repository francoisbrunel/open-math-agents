import Mathlib.Tactic

namespace PaquetsTranslates687
open Finset

/-- Avoiding every previously designated cell rules out at most one
translation for each pair of old and new cells. -/
theorem place {G : Type*} [AddCommGroup G] [DecidableEq G]
    (used template shifts : Finset G) (room : used.card*template.card < shifts.card) :
    ∃ d ∈ shifts, Disjoint used (template.image (fun n => d+n)) := by
  classical
  let bad := (used ×ˢ template).image (fun st => st.1-st.2)
  have bound : bad.card ≤ used.card*template.card := by
    simpa [bad] using (card_image_le (s := used ×ˢ template) (f := fun st => st.1-st.2))
  obtain ⟨d,hd,free⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt room)
  refine ⟨d,hd,disjoint_left.mpr ?_⟩
  intro n hn hit
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hit
  exact free (mem_image.mpr ⟨(d+s,s),mem_product.mpr ⟨hn,hs⟩,by simp⟩)

/-- Place all templates successively, preserving the original size of
each designated set. Each prime may have its own admissible shifts. -/
theorem pack {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (P : Finset ι) (shape shifts : ι → Finset G) (t : ℕ)
    (cap : ∀ p ∈ P, (shape p).card ≤ t)
    (room : ∀ p ∈ P, (P.card-1)*t*t < (shifts p).card) :
    ∃ d : ι → G, (∀ p ∈ P, d p ∈ shifts p) ∧
      (P : Set ι).PairwiseDisjoint (fun p => (shape p).image (fun n => d p+n)) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert p P hp ih =>
    have full := card_insert_of_notMem hp
    obtain ⟨d,valid,apart⟩ := ih (fun q hq => cap q (mem_insert_of_mem hq))
      (fun q hq => (Nat.mul_le_mul_right t (Nat.mul_le_mul_right t
        (Nat.sub_le P.card 1))).trans_lt (by simpa [full] using room q (mem_insert_of_mem hq)))
    let fiber (q : ι) := (shape q).image (fun n => d q+n)
    let used := P.biUnion fiber
    have size : used.card ≤ P.card*t := calc
      _ ≤ ∑ q ∈ P, (fiber q).card := card_biUnion_le
      _ ≤ ∑ _ ∈ P, t := sum_le_sum fun q hq =>
        card_image_le.trans (cap q (mem_insert_of_mem hq))
      _ = _ := by simp
    obtain ⟨offset,allowed,free⟩ := place used (shape p) (shifts p)
      ((Nat.mul_le_mul size (cap p (mem_insert_self p P))).trans_lt
        (by simpa [full] using room p (mem_insert_self p P)))
    let e := Function.update d p offset
    refine ⟨e,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | h
      · simpa [e] using allowed
      · simpa [e,Function.update_of_ne (show q≠p by rintro rfl; exact hp h)] using valid q h
    · intro i hi j hj ne
      change Disjoint ((shape i).image (fun n => e i+n)) ((shape j).image (fun n => e j+n))
      by_cases i0 : i=p
      · subst i
        have jp : j≠p := ne.symm
        have jm : j ∈ P := (mem_insert.mp hj).resolve_left jp
        have sub : fiber j ⊆ used := fun _ h => mem_biUnion.mpr ⟨j,jm,h⟩
        simpa only [e,Function.update_self,Function.update_of_ne jp,fiber] using (free.mono_left sub).symm
      · have im : i ∈ P := (mem_insert.mp hi).resolve_left i0
        by_cases j0 : j=p
        · subst j
          have sub : fiber i ⊆ used := fun _ h => mem_biUnion.mpr ⟨i,im,h⟩
          simpa only [e,Function.update_self,Function.update_of_ne i0,fiber] using free.mono_left sub
        · have jm : j ∈ P := (mem_insert.mp hj).resolve_left j0
          simpa only [e,Function.update_of_ne i0,Function.update_of_ne j0,Function.onFun] using apart im jm ne

/-- One common integer shift attains at least the mean number of rich
prime rows. The sets of rich residues may be different at each prime. -/
theorem rich_shift (P D : Finset ℕ) (good : ℕ → ℕ → Bool) (live : D.Nonempty) :
    ∃ d ∈ D, (∑ p ∈ P, (D.filter fun k => good p k).card) ≤
      D.card * (P.filter fun p => good p d).card := by
  obtain ⟨d,hd,maximal⟩ := D.exists_max_image (fun k => (P.filter fun p => good p k).card) live
  refine ⟨d,hd,?_⟩
  calc
    _ = ∑ k ∈ D, (P.filter fun p => good p k).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ D, (P.filter fun p => good p d).card :=
      sum_le_sum (fun k hk => maximal k hk)
    _ = _ := by simp

/-- For a common negative anchor, the complete chosen residue classes
are pairwise disjoint everywhere in the interval, even beyond the
designated points whose intermediate survival was checked. -/
theorem disjoint_full (P : Finset ℕ) (H d : ℕ)
    (sep : ∀ p ∈ P, ∀ q ∈ P, p≠q → p.Coprime q ∧ H+d<p*q) :
    (P : Set ℕ).PairwiseDisjoint (fun p => (Icc 1 H).filter fun n => p ∣ n+d) := by
  intro p hp q hq ne
  apply disjoint_left.mpr
  intro n h1 h2
  obtain ⟨hn,a⟩ := mem_filter.mp h1
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  obtain ⟨cop,limit⟩ := sep p hp q hq ne
  have div := cop.mul_dvd_of_dvd_of_dvd a (mem_filter.mp h2).2
  exact limit.not_ge ((Nat.le_of_dvd (by omega : 0<n+d) div).trans (by omega))

end PaquetsTranslates687
#print axioms PaquetsTranslates687.place
#print axioms PaquetsTranslates687.pack
#print axioms PaquetsTranslates687.rich_shift
#print axioms PaquetsTranslates687.disjoint_full
