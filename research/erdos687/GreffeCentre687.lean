import CentrePerce687
import ReparationProtegee687

namespace GreffeCentre687
open Finset

/-- Restore every site except the selected center after changing all
its old rows. E are the early rows, P the later rows, Q the reserve. -/
theorem repair (I U S E P Q : Finset ℕ) (old : ℕ → ℕ) (e : ℕ)
    (stock : S ⊆ U) (domain : U ⊆ I)
    (early : ∀ n ∈ I, n ∈ U ↔ ∀ p ∈ E, n%p ≠ old p%p)
    (full : ∀ n ∈ U, ∃ p ∈ P, n%p=old p%p)
    (disjoint : Disjoint (E ∪ P) Q)
    (neutral : ∀ c ∈ S, ∀ p ∈ E ∪ P ∪ Q, ∃ r : ℕ, c%p ≠ r%p)
    (room : ∀ c ∈ S, ∀ n ∈ U, n ≠ c → e ≤ (ReparationProtegee687.allowed Q {c} n).card)
    (energy : let A := fun p => I.filter fun n => n%p=old p%p
              (∑ p ∈ P, (S ∩ A p).card*(U ∩ A p).card) < S.card*(e+1)) :
    ∃ c ∈ S, ∃ a : ℕ → ℕ, ∀ n ∈ I,
      (∀ p ∈ E ∪ P ∪ Q, n%p ≠ a p%p) ↔ n=c := by
  classical
  let A := fun p => I.filter fun n => n%p=old p%p
  have whole (n : ℕ) (hu : n ∈ U) : ∃ p ∈ P, n ∈ A p := by
    obtain ⟨p,hp,h⟩ := full n hu
    exact ⟨p,hp,mem_filter.mpr ⟨domain hu,h⟩⟩
  obtain ⟨c,hc,small⟩ := CentrePerce687.center S U P A e whole energy
  let T := (CentrePerce687.exposed U P A c).erase c
  have fresh (n : ℕ) (hn : n ∈ T) : T.card ≤ (ReparationProtegee687.allowed Q {c} n).card := by
    obtain ⟨neq, exposed⟩ := mem_erase.mp hn
    exact (card_le_card (erase_subset _ _)).trans (small.trans (room c hc n (mem_filter.mp exposed).1 neq))
  have safe (p : ℕ) (hp : p ∈ Q) : ∃ r : ℕ, ∀ d ∈ ({c}:Finset ℕ), d%p ≠ r%p := by
    obtain ⟨r,hr⟩ := neutral c hc p (mem_union_right _ hp)
    exact ⟨r,by simpa using hr⟩
  obtain ⟨a,hit,avoid⟩ := ReparationProtegee687.finish T Q {c} fresh safe
  let b (p : ℕ) := if hp : p ∈ E ∪ P ∪ Q then
      Classical.choose (neutral c hc p hp) else 0
  let f (p : ℕ) := if p∈Q then a p else if c%p=old p%p then b p else old p
  have kept {p : ℕ} (hp : p ∈ E ∪ P) (away : c%p ≠ old p%p) : f p=old p := by
    have out : p ∉ Q := fun h => disjoint_left.mp disjoint hp h
    simp only [f,if_neg out,if_neg away]
  refine ⟨c,hc,f,?_⟩
  intro n hn
  constructor
  · intro none
    by_contra neq
    have hu : n ∈ U := (early n hn).mpr (by
      intro p hp h
      have cc := (early c (domain (stock hc))).mp (stock hc) p hp
      exact none p (mem_union_left _ (mem_union_left _ hp))
        (by rw [kept (mem_union_left _ hp) cc]; exact h))
    have exposed : n ∈ CentrePerce687.exposed U P A c := mem_filter.mpr ⟨hu,by
      intro p hp out nh
      have away : c%p ≠ old p%p := fun he => out (mem_filter.mpr ⟨domain (stock hc),he⟩)
      exact none p (mem_union_left _ (mem_union_right _ hp))
        (by rw [kept (mem_union_right _ hp) away]; exact (mem_filter.mp nh).2)⟩
    obtain ⟨p,hp,h⟩ := hit n (mem_erase.mpr ⟨neq,exposed⟩)
    exact none p (mem_union_right _ hp) (by simpa only [f,if_pos hp] using h)
  · intro heq
    subst n
    intro p hp
    by_cases hq : p ∈ Q
    · simpa only [f,if_pos hq] using avoid p hq c (mem_singleton_self _)
    by_cases eqn : c%p=old p%p
    · simpa only [f,if_neg hq,if_pos eqn,b,dif_pos hp] using Classical.choose_spec (neutral c hc p hp)
    · simpa only [f,if_neg hq,if_neg eqn] using eqn

end GreffeCentre687
#print axioms GreffeCentre687.repair
