import HallCellules687

namespace DoubleReserveListes687
open Finset ReparationCellules687 HallCellules687

/-- Prescribe a list-feasible hit at every target, changing at most
one distinct row per target, with all other coordinates untouched. -/
theorem assign (P T : Finset ℕ) (D : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (valid : ∀ p ∈ P, a p ∈ D p)
    (room : ∀ n ∈ T, T.card ≤ (labels P D n).card) :
    ∃ K ⊆ P, K.card ≤ T.card ∧ ∃ b : ℕ → ℕ,
      (∀ p ∉ K, b p=a p) ∧ (∀ p ∈ P, b p ∈ D p) ∧
      ∀ n ∈ T, ∃ p ∈ K, n%p=b p := by
  classical
  let A (n : ↥T) := labels P D n.val
  have hall (U : Finset ↥T) : U.card ≤ (U.biUnion A).card := by
    by_cases empty : U=∅
    · simp [empty]
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
    have sub : A v ⊆ U.biUnion A := fun p hp => mem_biUnion.mpr ⟨v,hv,hp⟩
    exact (card_le_univ U).trans ((by simpa using room v.val v.property :
      (univ : Finset ↥T).card ≤ (A v).card).trans (card_le_card sub))
  obtain ⟨f,inj,sel⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let K := T.attach.image f
  let b (p : ℕ) := if u : ∃ v, f v=p then (Classical.choose u).val%p else a p
  have owner (v : ↥T) : b (f v) = v.val % f v := by
    have ex : ∃ w, f w=f v := ⟨v,rfl⟩
    simp only [b,dif_pos ex,inj (Classical.choose_spec ex)]
  have inside (v : ↥T) : f v ∈ P := (mem_filter.mp (sel v)).1
  refine ⟨K,?_,(card_image_le.trans (by simp)),b,?_,?_,?_⟩
  · intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact inside v
  · intro p hp
    have no : ¬ ∃ v, f v=p := fun ⟨v,e⟩ => hp (mem_image.mpr ⟨v,mem_attach ..,e⟩)
    simp only [b,dif_neg no]
  · intro p hp
    by_cases h : ∃ v, f v=p
    · obtain ⟨v,rfl⟩ := h
      rw [owner]
      exact (mem_filter.mp (sel v)).2
    · simpa only [b,dif_neg h] using valid p hp
  · intro n hn
    let v : ↥T := ⟨n,hn⟩
    exact ⟨f v,mem_image.mpr ⟨v,mem_attach ..,rfl⟩,(owner v).symm⟩

/-- Spend medium labels on the difficult sites first. A damaged original
row contributes at most L former hits. Repair the remaining sites with
fresh terminal labels, preserving all medium assignments. -/
theorem repair (P Q M S T U : Finset ℕ) (D : ℕ → Finset ℕ) (a : ℕ → ℕ) (L : ℕ)
    (medium : M ⊆ P) (fresh : Disjoint P Q)
    (valid : ∀ p ∈ P ∪ Q, a p ∈ D p)
    (base : ∀ n ∈ S, n ∉ U → ∃ p ∈ P, n%p=a p)
    (capacity : ∀ p ∈ M, (S.filter (fun n => n%p=a p)).card ≤ L)
    (special : ∀ n ∈ T, T.card ≤ (labels M D n).card)
    (ordinary : ∀ n ∈ S, n ∉ T → U.card+T.card*L ≤ (labels Q D n).card) :
    Integral (P ∪ Q) D S := by
  classical
  obtain ⟨K,sub,count,b,other,ok,hit⟩ := assign M T D a
    (fun p hp => valid p (mem_union_left _ (medium hp))) special
  let losses (p : ℕ) := S.filter (fun n => n%p=a p)
  let V := ((U ∪ K.biUnion losses) ∩ S) \ T
  have charge : (K.biUnion losses).card ≤ K.card*L := by
    calc
      _ ≤ ∑ p ∈ K, (losses p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ K, L := sum_le_sum fun p hp => capacity p (sub hp)
      _ = _ := by simp
  have bound : V.card ≤ U.card+T.card*L :=
    (card_le_card (sdiff_subset.trans inter_subset_left)).trans
      ((card_union_le ..).trans (Nat.add_le_add_left
        (charge.trans (Nat.mul_le_mul_right L count)) _))
  have legal (p : ℕ) (hp : p ∈ P ∪ Q) : b p ∈ D p := by
    by_cases h : p∈K
    · exact ok p (sub h)
    · rw [other p h]
      exact valid p hp
  obtain ⟨J,jsub,_,d,same,good,done⟩ := assign Q V D b
    (fun p hp => legal p (mem_union_right _ hp)) (fun n hn => bound.trans
      (ordinary n (mem_inter.mp (mem_sdiff.mp hn).1).2 (mem_sdiff.mp hn).2))
  have old (p : ℕ) (hp : p ∈ P) : d p=b p :=
    same p (fun h => disjoint_left.mp fresh hp (jsub h))
  refine ⟨d,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with h | h
    · rw [old p h]
      exact legal p hp
    · exact good p h
  · intro n hn
    by_cases hT : n∈T
    · obtain ⟨p,hp,h⟩ := hit n hT
      have hP := medium (sub hp)
      exact ⟨p,mem_union_left _ hP,by rw [old p hP]; exact h⟩
    by_cases hV : n∈V
    · obtain ⟨p,hp,h⟩ := done n hV
      exact ⟨p,mem_union_right _ (jsub hp),h⟩
    have outside : n ∉ U ∪ K.biUnion losses :=
      fun h => hV (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hn⟩,hT⟩)
    obtain ⟨p,hp,h⟩ := base n hn (fun u => outside (mem_union_left _ u))
    have safe : p ∉ K := fun hk => outside (mem_union_right _
      (mem_biUnion.mpr ⟨p,hk,mem_filter.mpr ⟨hn,h⟩⟩))
    exact ⟨p,mem_union_left _ hp,by rw [old p hp,other p safe]; exact h⟩

end DoubleReserveListes687
#print axioms DoubleReserveListes687.assign
#print axioms DoubleReserveListes687.repair
