import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace CapaciteMenu687
open Finset

def aligned (S P : Finset ℕ) (D b : ℤ) : Finset ℕ :=
  S.filter fun n => ∃ p ∈ P, (p : ℤ) ∣ D*(n : ℤ)-b

/-- Two candidate centers can agree at a prime only if it divides
their cross difference. This includes negative numerators. -/
theorem collision {p r D E b c : ℤ}
    (first : p ∣ D*r-b) (second : p ∣ E*r-c) : p ∣ b*E-c*D := by
  obtain ⟨u,hu⟩ := first
  obtain ⟨v,hv⟩ := second
  refine ⟨v*D-u*E,?_⟩
  calc
    b*E-c*D = (E*r-c)*D-(D*r-b)*E := by ring
    _ = p*(v*D-u*E) := by rw [hu,hv]; ring

/-- A full cover pays the joint capacity of the represented classes
plus the charges of the exceptional primes on the same survivor set. -/
theorem stock (S P C X : Finset ℕ) (a D b : ℕ → ℤ)
    (cover : ∀ n ∈ S, ∃ p ∈ P, (p : ℤ) ∣ (n : ℤ)-a p)
    (menu : ∀ p ∈ P, p ∉ X → ∃ i ∈ C, (p : ℤ) ∣ D i*a p-b i) :
    S.card ≤ (C.biUnion (fun i => aligned S P (D i) (b i))).card +
      ∑ p ∈ X, (S.filter (fun n : ℕ => (p : ℤ) ∣ (n : ℤ)-a p)).card := by
  classical
  let free (p : ℕ) := S.filter (fun n : ℕ => (p : ℤ) ∣ (n : ℤ)-a p)
  have sub : S ⊆ C.biUnion (fun i => aligned S P (D i) (b i)) ∪ X.biUnion free := by
    intro n hn
    obtain ⟨p,hp,hit⟩ := cover n hn
    by_cases outside : p ∈ X
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,outside,mem_filter.mpr ⟨hn,hit⟩⟩)
    obtain ⟨i,hi,ok⟩ := menu p hp outside
    apply mem_union_left
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,p,hp,?_⟩⟩
    obtain ⟨u,hu⟩ := hit
    obtain ⟨v,hv⟩ := ok
    refine ⟨u*D i+v,?_⟩
    calc
      D i*(n : ℤ)-b i = ((n : ℤ)-a p)*D i+(D i*a p-b i) := by ring
      _ = (p : ℤ)*(u*D i+v) := by rw [hu,hv]; ring
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))

end CapaciteMenu687
#print axioms CapaciteMenu687.collision
#print axioms CapaciteMenu687.stock
