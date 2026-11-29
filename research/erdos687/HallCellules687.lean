import ReparationCellules687
import Mathlib.Combinatorics.Hall.Finite

namespace HallCellules687
open Finset ReparationCellules687

def labels (P : Finset ℕ) (D : ℕ → Finset ℕ) (n : ℕ) := P.filter fun p => n%p ∈ D p
def pool (P : Finset ℕ) (D : ℕ → Finset ℕ) (T : Finset ℕ) := T.biUnion (labels P D)

theorem matching (P S T : Finset ℕ) (D : ℕ → Finset ℕ)
    (hall : ∀ U ⊆ S \ T, U.card ≤ (pool P D U \ pool P D T).card) :
    ∃ f : ↥(S \ T) → ℕ, Function.Injective f ∧ ∀ v, f v ∈ labels P D v.val \ pool P D T := by
  classical
  let R := S \ T
  let candidates (v : ↥R) := labels P D v.val \ pool P D T
  have condition (F : Finset ↥R) : F.card ≤ (F.biUnion candidates).card := by
    let U := F.image Subtype.val
    have sub : U ⊆ R := by
      intro n hn
      obtain ⟨v,_,rfl⟩ := mem_image.mp hn
      exact v.property
    have eq : F.biUnion candidates = pool P D U \ pool P D T := by
      ext p
      simp only [candidates,pool,U,mem_biUnion,mem_sdiff,mem_image]
      constructor
      · rintro ⟨v,hv,ok,out⟩
        exact ⟨⟨v.val,⟨v,hv,rfl⟩,ok⟩,out⟩
      · rintro ⟨⟨_,⟨v,hv,rfl⟩,ok⟩,out⟩
        exact ⟨v,hv,ok,out⟩
    rw [eq,←card_image_of_injective F Subtype.val_injective]
    exact hall U sub
  exact (all_card_le_biUnion_card_iff_existsInjective' candidates).mp condition

/-- Use distinct labels outside the neighborhood of the part already
covered. Such assignments preserve every hit in the covered part. -/
theorem extend (P S T : Finset ℕ) (D : ℕ → Finset ℕ) (covered : Integral P D T)
    (hall : ∀ U ⊆ S \ T, U.card ≤ (pool P D U \ pool P D T).card) :
    Integral P D S := by
  classical
  let R := S \ T
  obtain ⟨f,inj,choice⟩ := matching P S T D hall
  obtain ⟨a,valid,hit⟩ := covered
  let b (p : ℕ) := if u : ∃ v, f v=p then (Classical.choose u).val % p else a p
  have at_owner (v : ↥R) : b (f v) = v.val % f v := by
    have h : ∃ u, f u=f v := ⟨v,rfl⟩
    simp only [b,dif_pos h,inj (Classical.choose_spec h)]
  refine ⟨b,?_,?_⟩
  · intro p hp
    by_cases h : ∃ v, f v=p
    · obtain ⟨v,rfl⟩ := h
      rw [at_owner]
      exact (mem_filter.mp (mem_sdiff.mp (choice v)).1).2
    · simpa only [b,dif_neg h] using valid p hp
  · intro n hn
    by_cases h : n∈T
    · obtain ⟨p,hp,e⟩ := hit n h
      have belongs : p ∈ pool P D T := mem_biUnion.mpr
        ⟨n,h,mem_filter.mpr ⟨hp,e ▸ valid p hp⟩⟩
      have absent : ¬∃ v, f v=p := by
        rintro ⟨v,rfl⟩
        exact (mem_sdiff.mp (choice v)).2 belongs
      exact ⟨p,hp,by simpa only [b,dif_neg absent] using e⟩
    · let v : ↥R := ⟨n,mem_sdiff.mpr ⟨hn,h⟩⟩
      exact ⟨f v,(mem_filter.mp (mem_sdiff.mp (choice v)).1).1,(at_owner v).symm⟩

theorem decomposition (P S : Finset ℕ) (D : ℕ → Finset ℕ) :
    ∃ T ⊆ S, (∀ U ⊆ S, (U.card:ℤ)-(pool P D U).card ≤ (T.card:ℤ)-(pool P D T).card) ∧
      ∀ U ⊆ S \ T, U.card ≤ (pool P D U \ pool P D T).card := by
  classical
  let N := pool P D
  let defect (F : Finset ℕ) := (F.card:ℤ)-(N F).card
  obtain ⟨T,mem,maximal⟩ := S.powerset.exists_max_image defect ⟨∅,by simp⟩
  have sub := mem_powerset.mp mem
  refine ⟨T,sub,fun U hU => maximal U (mem_powerset.mpr hU),?_⟩
  intro U hU
  have dis : Disjoint T U := disjoint_left.mpr (fun n hn hu => (mem_sdiff.mp (hU hu)).2 hn)
  have joint := maximal (T ∪ U) (mem_powerset.mpr (union_subset sub (hU.trans sdiff_subset)))
  have unionN : N (T∪U) = N T ∪ N U := by
    ext p
    simp only [N,pool,mem_biUnion,mem_union]
    aesop
  dsimp only [defect] at joint
  rw [card_union_of_disjoint dis,unionN] at joint
  have eq : (N T ∪ N U).card = (N T).card + (N U \ N T).card := by
    have h : Disjoint (N T) (N U \ N T) :=
      disjoint_left.mpr (fun n hn hu => (mem_sdiff.mp hu).2 hn)
    rw [← card_union_of_disjoint h]
    congr 1
    ext n
    simp only [mem_union,mem_sdiff]
    tauto
  rw [eq] at joint
  change U.card ≤ (N U \ N T).card
  omega

theorem obstruction (P S : Finset ℕ) (D : ℕ → Finset ℕ)
    (empty : Integral P D ∅) (impossible : ¬Integral P D S) :
    ∃ T ⊆ S, ¬Integral P D T ∧ (pool P D T).card < T.card := by
  classical
  obtain ⟨T,sub,best,hall⟩ := decomposition P S D
  refine ⟨T,sub,fun h => impossible (extend P S T D h hall),?_⟩
  by_contra! neg
  apply impossible (extend P S ∅ D empty ?_)
  intro U hU
  have h := best U (hU.trans sdiff_subset)
  have card : U.card ≤ (pool P D U).card := by omega
  simpa [pool] using card

/-- An inclusion-minimal impossible collection of k point constraints
can have any permitted hit on at most k-1 different prime labels. -/
theorem minimal (P S : Finset ℕ) (D : ℕ → Finset ℕ)
    (empty : Integral P D ∅) (bad : ¬Integral P D S)
    (proper : ∀ T ⊂ S, Integral P D T) : (pool P D S).card < S.card := by
  obtain ⟨T,sub,no,small⟩ := obstruction P S D empty bad
  by_cases h : T=S
  · simpa [h] using small
  · exact False.elim (no (proper T (ssubset_of_subset_of_ne sub h)))

end HallCellules687
#print axioms HallCellules687.extend
#print axioms HallCellules687.obstruction
#print axioms HallCellules687.minimal
