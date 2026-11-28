import InverseNatif687

namespace Excedent687
open Extension687

/-- An excess of r surviving positions over the number of rows can be
certified by at most r rows covering exactly r more positions than rows. -/
theorem compact {S P : Finset ℕ} {r : ℕ} (size : S.card = P.card+r) :
    Completes S P ↔ ∃ T ⊆ S, ∃ Q ⊆ P, Q.card ≤ r ∧
      T.card = Q.card+r ∧ Completes T Q := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    let owner (n : ℕ) := if h : n ∈ S then Classical.choose (ha n h) else 0
    have assigned (n : ℕ) (hn : n ∈ S) :
        owner n ∈ P ∧ n % owner n = a (owner n) % owner n := by
      simpa only [owner,dif_pos hn] using Classical.choose_spec (ha n hn)
    let used := S.image owner
    have usedSub : used ⊆ P := by
      intro p hp
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hp
      exact (assigned n hn).1
    let rep (p : ℕ) := if h : p ∈ used then Classical.choose (Finset.mem_image.mp h) else 0
    have represents (p : ℕ) (hp : p ∈ used) : rep p ∈ S ∧ owner (rep p) = p := by
      simpa only [rep,dif_pos hp] using Classical.choose_spec (Finset.mem_image.mp hp)
    have inj : Set.InjOn rep used := by
      intro p hp q hq same
      rw [← (represents p hp).2, ← (represents q hq).2, same]
    let U := used.image rep
    have sub : U ⊆ S := by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      exact (represents p hp).1
    have uc : U.card = used.card := Finset.card_image_of_injOn inj
    have left : r ≤ (S \ U).card := by
      rw [Finset.card_sdiff_of_subset sub,uc]
      have := Finset.card_le_card usedSub
      omega
    obtain ⟨A,asub,ac⟩ := Finset.exists_subset_card_eq left
    let Q := A.image owner
    have aq : A ⊆ S := asub.trans Finset.sdiff_subset
    have qu : Q ⊆ used := Finset.image_subset_image aq
    have rq : Q.card ≤ r := (Finset.card_image_le).trans ac.le
    let B := Q.image rep
    have bu : B ⊆ U := Finset.image_subset_image qu
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha' hb =>
      (Finset.mem_sdiff.mp (asub ha')).2 (bu hb)
    refine ⟨A ∪ B, Finset.union_subset aq (bu.trans sub), Q, qu.trans usedSub, rq, ?_, a, ?_⟩
    · rw [Finset.card_union_of_disjoint dis,ac,show B.card = Q.card from
        Finset.card_image_of_injOn (inj.mono (by exact qu))]
      omega
    · intro n hn
      obtain h | h := Finset.mem_union.mp hn
      · exact ⟨owner n, Finset.mem_image_of_mem _ h, (assigned n (aq h)).2⟩
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        have facts := represents p (qu hp)
        exact ⟨p,hp,by simpa only [facts.2] using (assigned (rep p) facts.1).2⟩
  · rintro ⟨T,ts,Q,qp,_,cards,a,ha⟩
    have budget : (S \ T).card ≤ (P \ Q).card := by
      rw [Finset.card_sdiff_of_subset ts,Finset.card_sdiff_of_subset qp]
      omega
    obtain ⟨b,hb⟩ := completes_of_card budget
    refine ⟨fun p => if p ∈ Q then a p else b p, ?_⟩
    intro n hn
    by_cases inside : n ∈ T
    · obtain ⟨p,hp,ok⟩ := ha n inside
      exact ⟨p,qp hp,by simpa only [if_pos hp] using ok⟩
    · obtain ⟨p,hp,ok⟩ := hb n (Finset.mem_sdiff.mpr ⟨hn,inside⟩)
      obtain ⟨inP,out⟩ := Finset.mem_sdiff.mp hp
      exact ⟨p,inP,by simpa only [if_neg out] using ok⟩

end Excedent687

#print axioms Excedent687.compact
