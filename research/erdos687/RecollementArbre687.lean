import Mathlib.Tactic

namespace RecollementArbre687
open Finset

/-- Reindexing equal-size rational schedules leaves their marginals intact. -/
def Marginal {I : Type*} (f g : I → ℕ) : Prop :=
  ∃ e : Equiv.Perm I, ∀ i, f i=g (e i)

theorem marginal_of_count {I : Type*} [Fintype I] (f g : I → ℕ)
    (same : ∀ c, Nat.card {i // f i=c}=Nat.card {i // g i=c}) :
    Marginal f g := by
  classical
  let e (c : ℕ) : {i // f i=c} ≃ {i // g i=c} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using same c)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- Starting at the tail of the list, the next local problem shares at
most one prime with the problems already assembled. -/
def TreeOrder (labels : ℕ → Finset ℕ) : List ℕ → Prop
  | [] => True
  | b::bs => TreeOrder labels bs ∧ ∃ r : ℕ,
      ∀ j∈bs,∀ p∈labels j, p∈labels b → p=r

/-- Acyclic local schedules with compatible one-prime marginals can all
be realized on the same slots. Within each block the entire joint law
is preserved by one permutation, including correlations between primes. -/
theorem glue {I : Type*} (labels : ℕ → Finset ℕ) (ref : I → ℕ → ℕ)
    (localRows : ℕ → I → ℕ → ℕ)
    (individual : ∀ b p, Marginal (fun i => localRows b i p) (fun i => ref i p))
    (bs : List ℕ) (order : TreeOrder labels bs) :
    ∃ rows : I → ℕ → ℕ,
      (∀ p, Marginal (fun i => rows i p) (fun i => ref i p)) ∧
      ∀ b∈bs, ∃ e : Equiv.Perm I, ∀ i p, p∈labels b → rows i p=localRows b (e i) p := by
  classical
  induction bs with
  | nil => exact ⟨ref,fun _ => ⟨Equiv.refl _,fun _ => rfl⟩,by simp⟩
  | cons b bs ih =>
    obtain ⟨oldOrder,r,joint⟩ := order
    obtain ⟨old,prior,blocks⟩ := ih oldOrder
    obtain ⟨u,hu⟩ := prior r
    obtain ⟨v,hv⟩ := individual b r
    let e := u.trans v.symm
    have agreed (i : I) : old i r=localRows b (e i) r := by
      exact (hu i).trans (by simpa [e] using (hv (e i)).symm)
    let rows (i : I) (p : ℕ) := if p∈labels b then localRows b (e i) p else old i p
    refine ⟨rows,?_,?_⟩
    · intro p
      by_cases hp : p∈labels b
      · obtain ⟨f,hf⟩ := individual b p
        exact ⟨e.trans f,fun i => by simpa [rows,hp] using hf (e i)⟩
      · simpa [rows,hp] using prior p
    · intro j hj
      rcases List.mem_cons.mp hj with eqn|oldj
      · subst j
        exact ⟨e,fun i p hp => by simp [rows,hp]⟩
      · obtain ⟨g,hg⟩ := blocks j oldj
        refine ⟨g,fun i p hp => ?_⟩
        by_cases h : p∈labels b
        · obtain rfl := joint j oldj p hp h
          simpa [rows,h] using (agreed i).symm.trans (hg i p hp)
        · simpa [rows,h] using hg i p hp

end RecollementArbre687
#print axioms RecollementArbre687.marginal_of_count
#print axioms RecollementArbre687.glue
