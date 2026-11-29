import Mathlib.Tactic

namespace ComposantesTardives687
open Finset

/-- Each chosen label lies in a single marked component. For
components of size at most three and rows of size at most two, integer
allocation limits the total to one point per component plus one per label. -/
theorem total (I P : Finset ℕ) (part row : ℕ → Finset ℕ) (owner : ℕ → ℕ)
    (inside : ∀ p∈P, owner p∈I) (single : ∀ p∈P,row p⊆part (owner p))
    (two : ∀ p∈P,(row p).card≤2) (three : ∀ i∈I,(part i).card≤3) :
    (P.biUnion row).card≤I.card+P.card := by
  classical
  let fiber (i : ℕ) := P.filter fun p => owner p=i
  let U (i : ℕ) := (fiber i).biUnion row
  have per (i : ℕ) (hi : i∈I) : (U i).card≤1+(fiber i).card := by
    have sub : U i ⊆ part i := by
      intro n hn
      obtain ⟨p,hp,hn⟩ := mem_biUnion.mp hn
      obtain ⟨hP,eqn⟩ := mem_filter.mp hp
      simpa [eqn] using single p hP hn
    have size := (card_le_card sub).trans (three i hi)
    have byrows : (U i).card≤2*(fiber i).card := calc
      _ ≤ ∑ p ∈ fiber i,(row p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ fiber i,2 := sum_le_sum fun p hp => two p (mem_filter.mp hp).1
      _ = _ := by simp [Nat.mul_comm]
    omega
  have sub : P.biUnion row ⊆ I.biUnion U := by
    intro n hn
    obtain ⟨p,hp,hn⟩ := mem_biUnion.mp hn
    exact mem_biUnion.mpr ⟨owner p,inside p hp,mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,hn⟩⟩
  have card := card_eq_sum_card_fiberwise (f:=owner) (s:=P) (t:=I) (fun p hp => inside p hp)
  calc
    _ ≤ (I.biUnion U).card := card_le_card sub
    _ ≤ ∑ i ∈ I,(U i).card := card_biUnion_le
    _ ≤ ∑ i ∈ I,(1+(fiber i).card) := sum_le_sum per
    _ = _ := by simpa [sum_add_distrib,fiber] using congrArg (fun n => I.card+n) card.symm

def row (T : Finset ℕ) (p a : ℕ) := T.filter fun n => n%p=a%p

/-- It suffices to audit residue classes that actually meet the test set. -/
theorem by_atlas (I P T : Finset ℕ) (part : ℕ → Finset ℕ) (base : I.Nonempty)
    (atlas : ∀ p∈P, ∀ n∈T, (row T p n).card≤2 ∧ ∃ i∈I,row T p n⊆part i)
    (three : ∀ i∈I,(part i).card≤3) (a : ℕ → ℕ) :
    (P.biUnion fun p => row T p (a p)).card≤I.card+P.card := by
  classical
  let R (p : ℕ) := row T p (a p)
  have entry (p : ℕ) (hp : p∈P) : (R p).card≤2 ∧ ∃ i∈I,R p⊆part i := by
    by_cases nonempty : (R p).Nonempty
    · obtain ⟨n,hn⟩ := nonempty
      obtain ⟨inT,hit⟩ := mem_filter.mp hn
      have same : R p=row T p n := by
        ext t
        simp only [R,row,mem_filter,hit]
      rw [same]
      exact atlas p hp n inT
    · obtain ⟨i,hi⟩ := base
      simp [not_nonempty_iff_eq_empty.mp nonempty,hi,show ∃ i, i∈I from ⟨i,hi⟩]
  choose owner valid using fun p : P => (entry p p.property).2
  let tag (p : ℕ) := if h : p∈P then owner ⟨p,h⟩ else 0
  exact total I P part R tag (fun p hp => by simpa [tag,hp] using (valid ⟨p,hp⟩).1)
    (fun p hp => by simpa [tag,hp] using (valid ⟨p,hp⟩).2)
    (fun p hp => (entry p hp).1) three

end ComposantesTardives687
#print axioms ComposantesTardives687.by_atlas
