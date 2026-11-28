import InverseNatif687

namespace PaquetsFinaux687
open Extension687

/-- A family of disjoint packets, with distinct row labels, certifies
completion as soon as all remaining positions fit on the unused rows. -/
theorem completes_of_packets {S P Q : Finset ℕ} {t : ℕ}
    (rows : Q ⊆ P) (G : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (inside : ∀ p ∈ Q, G p ⊆ S)
    (size : ∀ p ∈ Q, (G p).card = t)
    (separate : (↑Q : Set ℕ).PairwiseDisjoint G)
    (residue : ∀ p ∈ Q, ∀ n ∈ G p, n%p = a p%p)
    (budget : S.card + Q.card ≤ P.card + Q.card*t) : Completes S P := by
  classical
  let U := Q.biUnion G
  have sub : U ⊆ S := Finset.biUnion_subset.mpr inside
  have count : U.card = Q.card*t := by
    calc
      U.card = ∑ p ∈ Q, (G p).card := Finset.card_biUnion separate
      _ = ∑ _p ∈ Q, t := Finset.sum_congr rfl size
      _ = _ := by simp
  have remain : (S \ U).card ≤ (P \ Q).card := by
    rw [Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset rows,count]
    omega
  obtain ⟨b,hb⟩ := completes_of_card remain
  refine ⟨fun p => if p ∈ Q then a p else b p, ?_⟩
  intro n hn
  by_cases covered : n ∈ U
  · obtain ⟨p,hp,hg⟩ := Finset.mem_biUnion.mp covered
    exact ⟨p,rows hp,by simpa [hp] using residue p hp n hg⟩
  · obtain ⟨p,hp,eqn⟩ := hb n (Finset.mem_sdiff.mpr ⟨hn,covered⟩)
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨p,hp,by simpa [out] using eqn⟩

end PaquetsFinaux687

#print axioms PaquetsFinaux687.completes_of_packets
