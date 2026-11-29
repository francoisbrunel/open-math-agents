import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

namespace ReparationProtegee687
open Finset

def allowed (P D : Finset ℕ) (n : ℕ) :=
  P.filter fun p => ∀ d ∈ D, n % p ≠ d % p

/-- Enough admissible fresh primes at each site give a simultaneous
repair, with every protected site still untouched after all repairs. -/
theorem finish (S P D : Finset ℕ)
    (stock : ∀ n ∈ S, S.card ≤ (allowed P D n).card)
    (safe : ∀ p ∈ P, ∃ r : ℕ, ∀ d ∈ D, d % p ≠ r % p) :
    ∃ a : ℕ → ℕ, (∀ n ∈ S, ∃ p ∈ P, n % p = a p % p) ∧
      (∀ p ∈ P, ∀ d ∈ D, d % p ≠ a p % p) := by
  classical
  let adj := fun n : S => allowed P D n.val
  have hall (A : Finset S) : A.card ≤ (A.biUnion adj).card := by
    by_cases h : A.Nonempty
    · obtain ⟨j,hj⟩ := h
      have inc : adj j ⊆ A.biUnion adj := fun _ hx => mem_biUnion.mpr ⟨j,hj,hx⟩
      calc
        A.card ≤ S.card := by simpa using card_le_univ A
        _ ≤ (adj j).card := stock j j.property
        _ ≤ _ := card_le_card inc
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨e,inj,edge⟩ := (all_card_le_biUnion_card_iff_exists_injective adj).mp hall
  let a (p : ℕ) : ℕ := if h : ∃ j : S, e j = p then (Classical.choose h).val
    else if hp : p ∈ P then Classical.choose (safe p hp) else 0
  refine ⟨a, ?_, ?_⟩
  · intro n hn
    let j : S := ⟨n,hn⟩
    have yes : ∃ k : S, e k = e j := ⟨j,rfl⟩
    have eqn : Classical.choose yes = j := inj (Classical.choose_spec yes)
    exact ⟨e j,(mem_filter.mp (edge j)).1,by simp only [a,dif_pos yes,eqn]; rfl⟩
  · intro p hp d hd
    by_cases h : ∃ j : S, e j=p
    · have ok := (mem_filter.mp (edge (Classical.choose h))).2 d hd
      rw [Classical.choose_spec h] at ok
      simpa only [a,dif_pos h] using Ne.symm ok
    · simpa only [a,dif_neg h,dif_pos hp] using Classical.choose_spec (safe p hp) d hd

/-- A site is forbidden on at most one reserve row per protected
site when two distinct reserve primes cannot divide its difference. -/
theorem exclusions (P D : Finset ℕ) (n : ℕ)
    (one : ∀ d ∈ D, (P.filter fun p => n%p=d%p).card ≤ 1) :
    (P \ allowed P D n).card ≤ D.card := by
  classical
  let bad := fun d => P.filter fun p => n%p=d%p
  have sub : P \ allowed P D n ⊆ D.biUnion bad := by
    intro p hp
    obtain ⟨hp,out⟩ := mem_sdiff.mp hp
    simp only [allowed,mem_filter,hp,true_and,not_forall,not_not] at out
    obtain ⟨d,hd,eqn⟩ := out
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hp,eqn⟩⟩
  calc
    _ ≤ (D.biUnion bad).card := card_le_card sub
    _ ≤ ∑ d ∈ D, (bad d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ D, 1 := sum_le_sum one
    _ = _ := by simp

def outside (I D used : Finset ℕ) (old : ℕ → ℕ) :=
  I.filter fun n => n ∉ D ∧ ∀ p ∈ used, n % p ≠ old p % p

/-- Exact prescribed survivors on the whole interval after a
protected completion. P can be the catalogue's primes through X. -/
theorem exact_survivors (I D P Q : Finset ℕ) (old : ℕ → ℕ) (sub : Q ⊆ P)
    (kept : ∀ p ∈ P \ Q, ∀ d ∈ D, d % p ≠ old p % p)
    (safe : ∀ p ∈ Q, ∃ r : ℕ, ∀ d ∈ D, d % p ≠ r % p)
    (one : ∀ n ∈ outside I D (P \ Q) old, ∀ d ∈ D,
      (Q.filter fun p => n%p=d%p).card ≤ 1)
    (room : (outside I D (P \ Q) old).card + D.card ≤ Q.card) :
    ∃ a : ℕ → ℕ, ∀ n ∈ I, (∀ p ∈ P, n % p ≠ a p % p) ↔ n ∈ D := by
  classical
  let S := outside I D (P \ Q) old
  have stock (n : ℕ) (hn : n ∈ S) : S.card ≤ (allowed Q D n).card := by
    have ex := exclusions Q D n (one n hn)
    have eqn := card_sdiff_add_card_eq_card (filter_subset (fun p => ∀ d ∈ D, n%p≠d%p) Q)
    change (Q \ allowed Q D n).card + (allowed Q D n).card = Q.card at eqn
    change S.card + D.card ≤ Q.card at room
    omega
  obtain ⟨a,hit,avoid⟩ := finish S Q D stock safe
  refine ⟨fun p => if p∈Q then a p else old p, ?_⟩
  intro n hn
  constructor
  · intro none
    by_contra out
    have hs : n ∈ S := mem_filter.mpr ⟨hn,out,fun p hp => by
      obtain ⟨inP,notQ⟩ := mem_sdiff.mp hp
      simpa only [if_neg notQ] using none p inP⟩
    obtain ⟨p,hp,h⟩ := hit n hs
    exact none p (sub hp) (by simpa only [if_pos hp] using h)
  · intro hd p hp
    by_cases h : p ∈ Q
    · simpa only [if_pos h] using avoid p h n hd
    · simpa only [if_neg h] using kept p (mem_sdiff.mpr ⟨hp,h⟩) n hd

end ReparationProtegee687

#print axioms ReparationProtegee687.finish
#print axioms ReparationProtegee687.exclusions
#print axioms ReparationProtegee687.exact_survivors
