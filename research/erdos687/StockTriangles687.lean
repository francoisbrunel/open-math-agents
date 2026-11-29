import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace StockTriangles687
open Finset

theorem admissible {T : Finset ℕ} {K : ℕ} (bound : T.card≤K)
    (small : ∀ p∈K.primesLE, ∀ n∈T,n%p≠0) (p : ℕ) (prime : p.Prime) :
    ∃ r<p, ∀ n∈T,n%p≠r := by
  by_cases low : p≤K
  · exact ⟨0,prime.pos,small p (Nat.mem_primesLE.mpr ⟨low,prime⟩)⟩
  · let B := T.image fun n => n%p
    have no : ¬range p ⊆ B := by
      intro sub
      have le := (card_le_card sub).trans (card_image_le (s:=T) (f:=fun n => n%p))
      simp only [card_range] at le
      omega
    obtain ⟨r,hr,hb⟩ := not_subset.mp no
    exact ⟨r,mem_range.mp hr,fun n hn eqn => hb (mem_image.mpr ⟨n,hn,eqn⟩)⟩

/-- Once the marked points are precisely the residual stock, their
integer deficit is exactly the deficit on the whole interval. -/
theorem uncovered {I B T L : Finset ℕ} (stock : I\B=T) :
    (I\(B∪L)).card + (T∩L).card = T.card := by
  have seteq : I\(B∪L)=T\L := by
    rw [←stock]
    ext n
    simp only [mem_sdiff,mem_union]
    tauto
  rw [seteq]
  exact card_sdiff_add_card_inter T L

end StockTriangles687
#print axioms StockTriangles687.admissible
#print axioms StockTriangles687.uncovered
