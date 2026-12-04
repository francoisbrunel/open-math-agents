import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace TripletsProprietaires687
open Finset

/-- A set tiled by disjoint nonconstant three-term arithmetic progressions. -/
inductive Packed : Finset ℕ → ℕ → Prop
  | empty : Packed ∅ 0
  | add {T : Finset ℕ} {k a b c : ℕ} (prev : Packed T k)
      (step : a+c=b+b) (ne : a ≠ c) (fresh : Disjoint T {a,b,c}) :
      Packed (T ∪ {a,b,c}) (k+1)

theorem Packed.size {T : Finset ℕ} {k : ℕ} (h : Packed T k) : T.card = 3*k := by
  induction h with
  | empty => simp
  | @add T k a b c prev step ne fresh ih =>
    have ab : a ≠ b := by omega
    have bc : b ≠ c := by omega
    rw [card_union_of_disjoint fresh,ih]
    simp [ab,ne,bc,Nat.mul_add]

/-- Greedy deletion until the remainder is progression free. The tiles
are kept as witnesses, so their lifts to the original row are disjoint. -/
theorem tile (F : Finset ℕ) (J : ℕ) (sub : F ⊆ range J) :
    ∃ T ⊆ F, ∃ k, Packed T k ∧ ThreeAPFree ((F \ T : Finset ℕ) : Set ℕ) ∧
      F.card ≤ 3*k + rothNumberNat J := by
  classical
  let choices := F.powerset.filter fun T => ∃ k, Packed T k
  have nonempty : choices.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),0,Packed.empty⟩⟩
  obtain ⟨T,good,best⟩ := exists_max_image choices Finset.card nonempty
  obtain ⟨inF,k,pack⟩ := mem_filter.mp good
  have inside := mem_powerset.mp inF
  have free : ThreeAPFree ((F \ T : Finset ℕ) : Set ℕ) := by
    rw [threeAPFree_iff_eq_right]
    intro a ha b hb c hc eqn
    by_contra ne
    obtain ⟨af,at'⟩ := mem_sdiff.mp ha
    obtain ⟨bf,bt⟩ := mem_sdiff.mp hb
    obtain ⟨cf,ct⟩ := mem_sdiff.mp hc
    have apart : Disjoint T {a,b,c} := by
      rw [Finset.disjoint_left]
      intro n hn
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl) <;> contradiction
    have tripleSub : ({a,b,c} : Finset ℕ) ⊆ F := by
      intro n hn
      simp only [mem_insert,mem_singleton] at hn
      rcases hn with rfl|rfl|rfl <;> assumption
    have next := Packed.add pack eqn ne apart
    have hnext : T ∪ {a,b,c} ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset inside tripleSub),k+1,next⟩
    have impossible := best _ hnext
    rw [next.size,pack.size] at impossible
    omega
  have residual := free.le_addRothNumber (t := range J) (sdiff_subset.trans sub)
  have sum := card_sdiff_add_card_eq_card inside
  rw [pack.size] at sum
  refine ⟨T,inside,k,pack,free,?_⟩
  change (F \ T).card ≤ rothNumberNat J at residual
  omega

/-- Independent cells may use their own quotient coordinate and length.
The owner's partition counts each physical site once. -/
theorem cells {ι : Type*} (P : Finset ι) (F : ι → Finset ℕ) (J : ι → ℕ)
    (sub : ∀ i ∈ P, F i ⊆ range (J i)) :
    ∃ (T : ι → Finset ℕ) (k : ι → ℕ),
      (∀ i ∈ P, T i ⊆ F i ∧ Packed (T i) (k i)) ∧
      ∑ i ∈ P, (F i).card ≤ 3*(∑ i ∈ P, k i) + ∑ i ∈ P, rothNumberNat (J i) := by
  classical
  have one (i : ι) : ∃ T k, i ∈ P → T ⊆ F i ∧ Packed T k ∧
      (F i).card ≤ 3*k + rothNumberNat (J i) := by
    by_cases hi : i ∈ P
    · obtain ⟨T,hs,k,hp,_,hc⟩ := tile (F i) (J i) (sub i hi)
      exact ⟨T,k,fun _ => ⟨hs,hp,hc⟩⟩
    · exact ⟨∅,0,fun h => (hi h).elim⟩
  choose T k h using one
  refine ⟨T,k,fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩,?_⟩
  simpa only [sum_add_distrib, Finset.mul_sum] using sum_le_sum (fun i hi => (h i hi).2.2)

end TripletsProprietaires687
#print axioms TripletsProprietaires687.tile
#print axioms TripletsProprietaires687.cells
