import PrefixePrescrit687
import Mathlib.Topology.MetricSpace.PiNat

namespace CategorieProfils687
open Finset Set PrefixePrescrit687

theorem open_cover (x H : ℕ) : IsOpen {a | Covers x H a} := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).isOpen_iff.mpr
  intro a ha
  refine ⟨PiNat.cylinder a (x+1),⟨a,x+1,rfl⟩,PiNat.self_mem_cylinder _ _,?_⟩
  intro b hb n hn
  obtain ⟨p,hp,pr,hit⟩ := ha n hn
  exact ⟨p,hp,pr,by rwa [PiNat.mem_cylinder_iff.mp hb p (by omega)]⟩

theorem cylinder_loss (m : ℕ) : ∃ D : ℕ, ∀ (f : ℕ → ℕ) x H a, Covers x H a →
    ∃ g ∈ PiNat.cylinder f m, Covers x (H-D) g := by
  classical
  let P := (range m).filter Nat.Prime
  refine ⟨(∏ p ∈ P, p)-1,?_⟩
  intro f x H a cover
  obtain ⟨b,fixed,covers⟩ := prescribe P (fun _ hp => (mem_filter.mp hp).2) a f cover
  let g (p : ℕ) := if p < m then f p else b p
  refine ⟨g,PiNat.mem_cylinder_iff.mpr (fun p hp => by simp [g,hp]),?_⟩
  intro n hn
  obtain ⟨p,hp,pr,hit⟩ := covers n hn
  refine ⟨p,hp,pr,?_⟩
  by_cases early : p < m
  · simpa [g,early,fixed p (mem_filter.mpr ⟨mem_range.mpr early,pr⟩)] using hit
  · simpa [g,early] using hit

def boundedProfiles (F : ℕ → ℕ) (k : ℕ × ℕ) : Set (ℕ → ℕ) :=
  ⋂ x, ⋂ (_ : k.2 ≤ x), {a | Covers x (k.1*F x+1) a}ᶜ

/-- A profile-dependent eventual bound on a nonmeagre family yields a
uniform bound on the length of every covered interval. The additive
constant is the product of the finitely prescribed primes minus one. -/
theorem uniform (F : ℕ → ℕ) (large : ¬ IsMeagre (⋃ k, boundedProfiles F k)) :
    ∃ K N D : ℕ, ∀ x ≥ N, ∀ H a, Covers x H a → H ≤ K * F x + D := by
  classical
  have closed (k) : IsClosed (boundedProfiles F k) :=
    isClosed_iInter fun x => isClosed_iInter fun _ => (open_cover x _).isClosed_compl
  obtain ⟨k,inside⟩ : ∃ k, (interior (boundedProfiles F k)).Nonempty := by
    by_contra! h
    apply large
    exact isMeagre_iUnion fun k =>
      ((closed k).isNowhereDense_iff.mpr (h k)).isMeagre
  obtain ⟨point,atPoint⟩ := inside
  obtain ⟨_,⟨f,m,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open atPoint isOpen_interior
  obtain ⟨D,transfer⟩ := cylinder_loss m
  refine ⟨k.1,k.2,D,?_⟩
  intro x hx H a cover
  obtain ⟨g,cg,covers⟩ := transfer f x H a cover
  have member := interior_subset (sub cg)
  have fail : ¬ Covers x (k.1*F x+1) g := (Set.mem_iInter.mp (Set.mem_iInter.mp member x) hx)
  by_contra! h
  apply fail
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  exact covers n (mem_Icc.mpr ⟨lo,by omega⟩)

/-- A category-generic single profile follows arbitrarily far-out
members of any sequence of covers up to a prescribed growing loss. -/
theorem residual_close (x H loss : ℕ → ℕ) (covered : ∀ j, ∃ a, Covers (x j) (H j) a)
    (large : ∀ J D, ∃ j ≥ J, D ≤ loss j) :
    {a | ∀ J, ∃ j ≥ J, Covers (x j) (H j-loss j) a} ∈ residual (ℕ → ℕ) := by
  classical
  let tail (J : ℕ) := ⋃ j, ⋃ (_ : J ≤ j), {a | Covers (x j) (H j-loss j) a}
  have good (J : ℕ) : tail J ∈ residual (ℕ → ℕ) := by
    apply residual_of_dense_open (isOpen_iUnion fun _ => isOpen_iUnion fun _ => open_cover _ _)
    apply dense_iff_inter_open.mpr
    rintro U op ⟨a,ha⟩
    obtain ⟨_,⟨f,m,rfl⟩,_,sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open ha op
    obtain ⟨D,transfer⟩ := cylinder_loss m
    obtain ⟨j,hj,hD⟩ := large J D
    obtain ⟨b,hb⟩ := covered j
    obtain ⟨g,hg,cv⟩ := transfer f _ _ _ hb
    refine ⟨g,sub hg,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,?_⟩⟩⟩
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    exact cv n (mem_Icc.mpr ⟨lo,by omega⟩)
  have eqsets : {a | ∀ J, ∃ j ≥ J, Covers (x j) (H j-loss j) a} = ⋂ J, tail J := by
    ext a
    simp [tail]
  rw [eqsets]
  exact countable_iInter_mem.mpr good

end CategorieProfils687
#print axioms CategorieProfils687.uniform
#print axioms CategorieProfils687.residual_close
