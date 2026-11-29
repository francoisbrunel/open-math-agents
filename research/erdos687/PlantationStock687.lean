import TranslationsProtegees687
import ReparationProtegee687

namespace PlantationStock687
open Finset

def touched (D : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) :=
  (D.filter fun n => n%p=a p%p).Nonempty
instance (D : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : Decidable (touched D a p) :=
  inferInstanceAs (Decidable (Finset.Nonempty _))
def cost (P D : Finset ℕ) (a cap : ℕ → ℕ) :=
  ∑ p ∈ P, if touched D a p then cap p else 0

theorem union_cost (P D B : Finset ℕ) (a cap : ℕ → ℕ) :
    cost P (D∪B) a cap≤cost P D a cap+cost P B a cap := by
  simp only [cost,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases h : touched (D∪B) a p
  · have hh := h
    obtain ⟨n,hn⟩ := hh
    obtain ⟨where_,hit⟩ := mem_filter.mp hn
    rcases mem_union.mp where_ with d|b
    · have hd : touched D a p := ⟨n,mem_filter.mpr ⟨d,hit⟩⟩
      simp [h,hd]
    · have hb : touched B a p := ⟨n,mem_filter.mpr ⟨b,hit⟩⟩
      simp [h,hb]
  · simp [h]

/-- Cost-controlled sequential placement. The menu at a step can depend
on every previously planted site, including their terminal congruences. -/
theorem plant (P : Finset ℕ) (a cap fee : ℕ → ℕ) (ok : ℕ → Finset ℕ → Prop)
    (menu : ℕ → Finset ℕ → Finset ℕ) (shape : ℕ → ℕ → Finset ℕ) (g : ℕ)
    (initial : ok 0 ∅)
    (advance : ∀ j<g, ∀ D, ok j D → ∀ t∈menu j D, ok (j+1) (D∪shape j t))
    (budget : ∀ j<g, ∀ D, ok j D →
      (∑ p ∈ P, ((menu j D).filter fun t => touched (shape j t) a p).card*cap p)
        < (menu j D).card*(fee j+1)) :
    ∃ D, ok g D ∧ cost P D a cap≤∑ j∈range g,fee j := by
  have stage (k : ℕ) (le : k≤g) : ∃ D, ok k D ∧ cost P D a cap≤∑ j∈range k,fee j := by
    induction k with
    | zero => exact ⟨∅,initial,by simp [cost,touched]⟩
    | succ k ih =>
      obtain ⟨D,hd,old⟩ := ih (by omega)
      obtain ⟨t,ht,small⟩ := TranslationsProtegees687.exists_shift (menu k D) P
        (fun t p => touched (shape k t) a p) cap (fee k) (budget k (by omega) D hd)
      refine ⟨D∪shape k t,advance k (by omega) D hd t ht,?_⟩
      rw [sum_range_succ]
      exact (union_cost P D _ a cap).trans (Nat.add_le_add old small)
  exact stage g le_rfl

/-- Erasing exactly the touched original rows and repairing with
fresh primes realizes the complete protected stock on the interval. -/
theorem realize (I D P Q : Finset ℕ) (a cap : ℕ → ℕ) (separate : Disjoint P Q)
    (full : ∀ n∈I, ∃ p∈P,n%p=a p%p)
    (size : ∀ p∈P,(I.filter fun n => n%p=a p%p).card≤cap p)
    (safe : ∀ p∈P∪Q, ∃ r : ℕ, ∀ d∈D,d%p≠r%p)
    (short : ∀ n∈I, n∉D → ∀ d∈D,(Q.filter fun p => n%p=d%p).card≤1)
    (room : cost P D a cap+D.card≤Q.card) :
    ∃ f : ℕ → ℕ, ∀ n∈I, (∀ p∈P∪Q,n%p≠f p%p) ↔ n∈D := by
  classical
  let b (p : ℕ) := if h : p∈P∪Q then
    (if touched D a p then Classical.choose (safe p h) else a p) else a p
  let kept := (P∪Q)\Q
  have preserved (p) (hp : p∈kept) (d) (hd : d∈D) : d%p≠b p%p := by
    have inU := (mem_sdiff.mp hp).1
    by_cases hit : touched D a p
    · simpa only [b,dif_pos inU,if_pos hit] using Classical.choose_spec (safe p inU) d hd
    · have avoids : d%p≠a p%p := fun h => hit ⟨d,mem_filter.mpr ⟨hd,h⟩⟩
      simpa [b,inU,hit] using avoids
  let S := ReparationProtegee687.outside I D kept b
  have sub : S ⊆ P.biUnion (fun p => if touched D a p then I.filter (fun n => n%p=a p%p) else ∅) := by
    intro n hn
    obtain ⟨inI,_,none⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hit⟩ := full n inI
    have inU : p∈P∪Q := mem_union_left _ hp
    have hk : p∈kept := mem_sdiff.mpr ⟨inU,disjoint_left.mp separate hp⟩
    have touched' : touched D a p := by
      by_contra no
      exact none p hk (by simpa [b,inU,no] using hit)
    refine mem_biUnion.mpr ⟨p,hp,?_⟩
    rw [if_pos touched']
    exact mem_filter.mpr ⟨inI,hit⟩
  have charge : S.card≤cost P D a cap := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    apply sum_le_sum
    intro p hp
    by_cases h : touched D a p
    · simpa [h] using size p hp
    · simp [h]
  exact ReparationProtegee687.exact_survivors I D (P∪Q) Q b (subset_union_right) preserved
    (fun p hp => safe p (mem_union_right _ hp))
    (fun n hn d hd => short n (mem_filter.mp hn).1 (mem_filter.mp hn).2.1 d hd)
    ((Nat.add_le_add_right charge D.card).trans room)

end PlantationStock687
#print axioms PlantationStock687.plant
#print axioms PlantationStock687.realize
