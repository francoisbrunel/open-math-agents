import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace RangFibres687
open Finset

/-- All rows in A admit disjoint subsets in single residue classes.
At tolerance t each subset may fall t short of its own row capacity. -/
def Packs (S A : Finset ℕ) (b : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ (r : ℕ → ℕ) (F : ℕ → Finset ℕ),
    (∀ p ∈ A, F p ⊆ S ∧ b p ≤ (F p).card + t ∧ ∀ n ∈ F p, n%p=r p%p) ∧
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)

private theorem layers (P : Finset ℕ) {d : ℕ → ℕ} {B : ℕ}
    (short : ∀ p ∈ P, d p ≤ B) :
    (∑ t ∈ range B, (P.filter fun p => t < d p).card) = ∑ p ∈ P, d p := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have e : (range B).filter (fun t => t < d p) = range (d p) := by
    ext t
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (short p hp),h⟩⟩
  simpa only [← card_filter,e,card_range]

/-- Simultaneous correction of the rowwise upper bound at all deficit
thresholds. The function rank may be any proved upper bound on the
number of disjoint near-maximal rows at the relevant tolerance. -/
theorem capacity (S P : Finset ℕ) (b rank : ℕ → ℕ) (B : ℕ)
    (rowBound : ∀ p ∈ P, ∀ r : ℕ, (S.filter fun n => n%p=r%p).card ≤ b p)
    (capBound : ∀ p ∈ P, b p ≤ B)
    (rankBound : ∀ t ∈ range B, ∀ A ⊆ P, Packs S A b t → A.card ≤ rank t)
    (cover : ∃ r : ℕ → ℕ, ∀ n ∈ S, ∃ p ∈ P, n%p=r p%p) :
    S.card + ∑ t ∈ range B, (P.card-rank t) ≤ ∑ p ∈ P, b p := by
  classical
  obtain ⟨r,cover⟩ := cover
  let owner (n : ℕ) := if h : n ∈ S then (cover n h).choose else 0
  have owns (n : ℕ) (hn : n ∈ S) : owner n ∈ P ∧ n%(owner n)=r (owner n)%(owner n) := by
    simpa only [owner,dif_pos hn] using (cover n hn).choose_spec
  let F (p : ℕ) := S.filter fun n => owner n=p
  have load (p : ℕ) (hp : p ∈ P) : (F p).card ≤ b p := by
    apply (card_le_card ?_).trans (rowBound p hp (r p))
    intro n h
    obtain ⟨hn,hp'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hn,hp' ▸ (owns n hn).2⟩
  let d (p : ℕ) := b p - (F p).card
  have one (t : ℕ) (ht : t ∈ range B) :
      P.card-rank t ≤ (P.filter fun p => t<d p).card := by
    let A := P.filter fun p => d p ≤ t
    have pack : Packs S A b t := by
      refine ⟨r,F,?_,?_⟩
      · intro p hp
        have u := (mem_filter.mp hp).2
        change b p - (F p).card ≤ t at u
        refine ⟨filter_subset _ _,by omega,?_⟩
        intro n hn
        obtain ⟨hs,he⟩ := mem_filter.mp hn
        exact he ▸ (owns n hs).2
      · intro p hp q hq diff
        apply disjoint_left.mpr
        intro n hn hm
        exact diff ((mem_filter.mp hn).2.symm.trans (mem_filter.mp hm).2)
    have lim := rankBound t ht A (filter_subset _ _) pack
    have count : A.card + (P.filter fun p => t<d p).card=P.card := by
      simpa only [A,not_le] using P.card_filter_add_card_filter_not (fun p => d p ≤ t)
    omega
  have cost := sum_le_sum one
  rw [layers P (fun p hp => (Nat.sub_le _ _).trans (capBound p hp))] at cost
  have eq : S.card + (∑ p ∈ P, d p) = ∑ p ∈ P, b p := by
    rw [card_eq_sum_card_fiberwise (f := owner) (fun n hn => (owns n hn).1), ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    change (F p).card + (b p-(F p).card)=b p
    exact Nat.add_sub_of_le (load p hp)
  exact (Nat.add_le_add_left cost S.card).trans eq.le

end RangFibres687
#print axioms RangFibres687.capacity
