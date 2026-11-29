import Mathlib.Tactic

namespace DeuxRetouches687
open Finset

/-- Two private witnesses per old row can prove that even two arbitrary
residue changes cannot extend a specified cover. Witnesses may coincide. -/
theorem at_least_three (P : Finset ℕ) (a f u v : ℕ → ℕ) (target : ℕ)
    (miss : ∀ p∈P, target%p≠a p%p)
    (privateU : ∀ p∈P, ∀ q∈P, u p%q=a q%q ↔ q=p)
    (privateV : ∀ p∈P, ∀ q∈P, v p%q=a q%q ↔ q=p)
    (noSwap : ∀ p∈P, ∀ q∈P, p≠q →
      ¬(u q%p=target%p ∧ v q%p=target%p ∧ u p%q=v p%q))
    (hit : ∃ p∈P, target%p=f p%p)
    (hitU : ∀ p∈P, ∃ q∈P, u p%q=f q%q)
    (hitV : ∀ p∈P, ∃ q∈P, v p%q=f q%q) :
    3≤(P.filter fun p => a p%p≠f p%p).card := by
  classical
  let S := P.filter fun p => a p%p≠f p%p
  by_contra! low
  obtain ⟨p,hp,newHit⟩ := hit
  have pS : p∈S := mem_filter.mpr ⟨hp,fun eqn => miss p hp (newHit.trans eqn.symm)⟩
  have other {j n : ℕ} (hj : j∈S)
      (old : ∀ q∈P,n%q=a q%q ↔ q=j) (new : ∃ q∈P,n%q=f q%q) :
      ∃ q∈S, q≠j ∧ n%q=f q%q := by
    obtain ⟨q,hq,cover⟩ := new
    have ne : q≠j := by
      rintro rfl
      exact (mem_filter.mp hj).2 (((old q hq).mpr rfl).symm.trans cover)
    exact ⟨q,mem_filter.mpr ⟨hq,fun e => ne ((old q hq).mp (cover.trans e.symm))⟩,ne,cover⟩
  obtain ⟨q,qS,qp,up⟩ := other pS (privateU p hp) (hitU p hp)
  have hq := (mem_filter.mp qS).1
  have sub : {p,q}⊆S := by
    intro j hj
    rcases (show j=p ∨ j=q by simpa using hj) with rfl|rfl
    · exact pS
    · exact qS
  have eqn : {p,q}=S := eq_of_subset_of_card_le sub (by
    simp only [card_insert_of_notMem (show p∉({q}:Finset ℕ) by simp [qp.symm]),card_singleton]
    change (P.filter fun p => a p%p≠f p%p).card≤1+1
    omega)
  have either {j} (hj : j∈S) : j=p ∨ j=q := by simpa [←eqn] using hj
  obtain ⟨j,hj,ne,jh⟩ := other pS (privateV p hp) (hitV p hp)
  have je : j=q := (either hj).resolve_left ne
  subst j
  obtain ⟨k,hk,ne',kh⟩ := other qS (privateU q hq) (hitU q hq)
  have ke : k=p := (either hk).resolve_right ne'
  subst k
  obtain ⟨l,hl,ne'',lh⟩ := other qS (privateV q hq) (hitV q hq)
  have leq : l=p := (either hl).resolve_right ne''
  subst l
  exact noSwap _ hp _ hq qp.symm ⟨kh.trans newHit.symm,lh.trans newHit.symm,up.trans jh.symm⟩

end DeuxRetouches687
#print axioms DeuxRetouches687.at_least_three
