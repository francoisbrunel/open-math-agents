import Mathlib.Tactic

namespace RigiditePrivee687
open Finset

/-- Every private site of a changed row must be recaptured by another
changed row. Capacities may count intersections with the original row. -/
theorem recapture (W P : Finset ℕ) (p : ℕ) (a b cap : ℕ → ℕ)
    (privateRow : ∀ n ∈ W, n%p=a p%p ∧
      ∀ q ∈ P, n%q=a q%q → q=p)
    (changed : a p%p ≠ b p%p)
    (complete : ∀ n ∈ W, ∃ q ∈ P, n%q=b q%q)
    (bound : ∀ q ∈ P, q≠p → a q%q≠b q%q →
      (W.filter fun n => n%q=b q%q).card ≤ cap q) :
    W.card ≤ ∑ q ∈ P.filter (fun q => q≠p ∧ a q%q≠b q%q), cap q := by
  let D := P.filter fun q => q≠p ∧ a q%q≠b q%q
  let row (q : ℕ) := W.filter fun n => n%q=b q%q
  have inc : W ⊆ D.biUnion row := by
    intro n hn
    obtain ⟨q,hq,hit⟩ := complete n hn
    obtain ⟨hp,only⟩ := privateRow n hn
    have ne : q ≠ p := by rintro rfl; exact changed (hp.symm.trans hit)
    have diff : a q%q ≠ b q%q := fun h => ne (only q hq (hit.trans h.symm))
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,ne,diff⟩,mem_filter.mpr ⟨hn,hit⟩⟩
  exact (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum fun q hq => by
    obtain ⟨inP,ne,diff⟩ := mem_filter.mp hq
    exact bound q inP ne diff))

/-- Two congruences with coprime moduli give at most one point per
quotient by their product. This uses the actual endpoint of the interval. -/
theorem intersection (W : Finset ℕ) (H p q r s : ℕ) (co : p.Coprime q)
    (within : ∀ n ∈ W, n≤H) (old : ∀ n ∈ W, n%p=r%p) :
    (W.filter fun n => n%q=s%q).card ≤ H/(p*q)+1 := by
  let V := W.filter fun n => n%q=s%q
  let f (n : ℕ) := n/(p*q)
  have inj : Set.InjOn f (↑V) := by
    intro n hn m hm eqn
    obtain ⟨inN,hitN⟩ := mem_filter.mp hn
    obtain ⟨inM,hitM⟩ := mem_filter.mp hm
    have same : n%(p*q)=m%(p*q) := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(old n inN).trans (old m inM).symm,hitN.trans hitM.symm⟩
    change n/(p*q)=m/(p*q) at eqn
    calc
      n = n%(p*q)+(p*q)*(n/(p*q)) := (Nat.mod_add_div _ _).symm
      _ = m%(p*q)+(p*q)*(m/(p*q)) := by rw [same,eqn]
      _ = m := Nat.mod_add_div _ _
  have sub : V.image f ⊆ range (H/(p*q)+1) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (within n (mem_filter.mp hn).1)))
  simpa [card_image_of_injOn inj,V] using card_le_card sub

theorem recapture_crt (W P : Finset ℕ) (H p : ℕ) (a b : ℕ → ℕ)
    (within : ∀ n ∈ W, n≤H) (coprime : ∀ q ∈ P, q≠p → p.Coprime q)
    (privateRow : ∀ n ∈ W, n%p=a p%p ∧ ∀ q ∈ P, n%q=a q%q → q=p)
    (changed : a p%p ≠ b p%p) (complete : ∀ n ∈ W, ∃ q ∈ P, n%q=b q%q) :
    W.card ≤ ∑ q ∈ P.filter (fun q => q≠p ∧ a q%q≠b q%q), (H/(p*q)+1) :=
  recapture W P p a b _ privateRow changed complete fun q hq ne _ =>
    intersection W H p q (a p) (b q) (coprime q hq ne) within (fun n hn => (privateRow n hn).1)

/-- A packing with a different set of rigid coordinates at each centre.
The alphabet may vary by coordinate. The distance used by the caller
only has to force agreement on the rigid coordinates of nearby centres. -/
theorem packing {ι α : Type*} [DecidableEq α] (good ambient : Finset α)
    (coord : α → ι → ℕ) (distinguish : Function.Injective coord)
    (locked : α → ι → Prop) (ball : α → Finset α) (m : ℕ)
    (inside : ∀ a ∈ good, ball a ⊆ ambient)
    (size : ∀ a ∈ good, m ≤ (ball a).card)
    (edits : ∀ a ∈ good, ∀ y ∈ ball a, ∀ p, ¬locked a p → coord a p=coord y p)
    (rigid : ∀ a ∈ good, ∀ b ∈ good, ∀ y ∈ ball a, y ∈ ball b →
      ∀ p, locked a p ∨ locked b p → coord a p=coord b p) :
    good.card*m ≤ ambient.card := by
  classical
  have dis : (good : Set α).PairwiseDisjoint ball := by
    intro a ha b hb ne
    refine disjoint_left.mpr ?_
    intro y ya yb
    apply ne
    apply distinguish
    funext p
    by_cases lock : locked a p ∨ locked b p
    · exact rigid a ha b hb y ya yb p lock
    · push_neg at lock
      exact (edits a ha y ya p lock.1).trans (edits b hb y yb p lock.2).symm
  have sub : good.biUnion ball ⊆ ambient := by
    intro y hy
    obtain ⟨a,ha,ya⟩ := mem_biUnion.mp hy
    exact inside a ha ya
  calc
    good.card*m = ∑ _a ∈ good, m := by simp
    _ ≤ ∑ a ∈ good, (ball a).card := sum_le_sum size
    _ = (good.biUnion ball).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

end RigiditePrivee687
#print axioms RigiditePrivee687.recapture
#print axioms RigiditePrivee687.recapture_crt
#print axioms RigiditePrivee687.packing
