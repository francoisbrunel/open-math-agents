import CentreSurPrimes687

namespace FenetreCentre687
open Finset CentreSurPrimes687

/-- Transport the source survivor count into a middle interval using
the actual classes of the covering on the full interval. -/
theorem window {H T z : ℕ} (a : ℕ → ℕ) (ht : T≤H) :
    ∃ (S : Finset ℕ) (b : ℕ → ℕ), S ⊆ survivors z H a ∧
      S.card=(survivors z T b).card ∧
      ∀ c ∈ S, (H-T)/2<c ∧ c+(H-T)/2≤H := by
  let d := (H-T)/2
  let b (p : ℕ) := a p+(p-d%p)
  let f : ℕ ↪ ℕ := ⟨fun n => d+n,fun _ _ eqn => Nat.add_left_cancel eqn⟩
  let S := (survivors z T b).map f
  have inside (n : ℕ) (hn : n ∈ survivors z T b) : 1 ≤ n ∧ n ≤ T :=
    mem_Icc.mp (mem_filter.mp hn).1
  refine ⟨S,b,?_,card_map _,?_⟩
  · intro c hc
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hc
    have range := inside n hn
    change d+n ∈ survivors z H a
    refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [d]; omega),?_⟩
    intro p hp hit
    have eqn := (RayonUnite687.translate_iff n (a p) d p (Nat.mem_primesLE.mp hp).2.pos).mpr hit
    exact (mem_filter.mp hn).2 p hp eqn
  · intro c hc
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hc
    have range := inside n hn
    change d < d+n ∧ d+n+d≤H
    dsimp [d]
    omega

end FenetreCentre687
#print axioms FenetreCentre687.window
