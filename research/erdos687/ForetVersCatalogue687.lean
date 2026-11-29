import CouvertureArbre687
import InverseNatif687

namespace ForetVersCatalogue687
open Finset RecollementArbre687 CouvertureArbre687

def hits (n p r : ℕ) := n%p=r%p
instance (n p : ℕ) : DecidablePred (hits n p) := fun r => inferInstanceAs (Decidable (n%p=r%p))

/-- If fractional terminal rows cover the indicated survivors on an
acyclic support, one integral assignment covers them simultaneously.
Each exceptional surviving site costs at most one fresh prime. -/
theorem lower {z x y H N : ℕ} (zx : z≤x) (xy : x≤y)
    (early : ℕ → ℕ) (ref : Fin (N+1) → ℕ → ℕ) (labels : ℕ → Finset ℕ)
    (kept : List ℕ) (exceptional : Finset ℕ)
    (split : ∀ n∈Transfert687.survivors z H early, n∈kept ∨ n∈exceptional)
    (band : ∀ n∈kept, ∀ p∈labels n, z<p ∧ p≤x ∧ p.Prime)
    (order : TreeOrder labels kept)
    (demand : ∀ n∈kept, N+1≤∑ p∈labels n,(hitSlots hits ref n p).card)
    (repair : exceptional.card≤(y.primesLE\x.primesLE).card) :
    H≤Erdos687.Y y := by
  classical
  obtain ⟨rows,_,good⟩ := all_sites hits ref labels kept order
  let a (p : ℕ) := if p≤z then early p else rows 0 p
  apply Transfert687.le_Y_of_covered
  apply Bords687.finish_singletons xy a
  apply le_trans _ repair
  apply card_le_card
  intro n hn
  obtain ⟨inI,remaining⟩ := mem_filter.mp hn
  have old : n∈Transfert687.survivors z H early := by
    refine mem_filter.mpr ⟨inI,fun p hp => ?_⟩
    obtain ⟨bound,pr⟩ := Nat.mem_primesLE.mp hp
    simpa [a,bound] using remaining p (Nat.mem_primesLE.mpr ⟨bound.trans zx,pr⟩)
  rcases split n old with inK|exc
  · have hcard := good n inK
    rw [Fintype.card_fin,min_eq_left (demand n inK)] at hcard
    have total : (labels n).biUnion (hitSlots hits rows n)=univ :=
      eq_univ_of_card _ (by simpa using hcard)
    have zeroMem : (0 : Fin (N+1))∈(labels n).biUnion (hitSlots hits rows n) := by simp [total]
    obtain ⟨p,hp,slot⟩ := mem_biUnion.mp zeroMem
    obtain ⟨large,bound,pr⟩ := band n inK p hp
    have eqn := (mem_filter.mp slot).2
    exact (remaining p (Nat.mem_primesLE.mpr ⟨bound,pr⟩)
      (by simpa [a,hits,not_le.mpr large] using eqn)).elim
  · exact exc

end ForetVersCatalogue687
#print axioms ForetVersCatalogue687.lower
