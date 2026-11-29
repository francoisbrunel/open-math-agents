import ChargesFenetres687
import ReparationProtegee687

namespace MinimumMilieu687
open Finset ChargesFenetres687

/-- Uniform concentration about a multiple of the original stock
survives optimization of the entire early assignment. -/
theorem optimum {A : Type*} (before after : A → ℝ) (i j : A) {v e : ℝ}
    (vpos : 0≤v) (orig : ∀ a, before i≤before a)
    (obs : ∀ a, after j≤after a) (band : ∀ a, |after a-v*before a|≤e) :
    |after j-v*before i|≤e := by
  obtain ⟨lo,_⟩ := abs_le.mp (band j)
  obtain ⟨_,hi⟩ := abs_le.mp (band i)
  have h := mul_le_mul_of_nonneg_left (orig j) vpos
  exact abs_le.mpr ⟨by linarith,by linarith [obs i]⟩

/-- Exact completion after optimizing the early assignment, when each
terminal row hits at most one survivor. -/
theorem completion {A : Type*} (S : A → Finset ℕ) (P : Finset ℕ) (best : A)
    (small : ∀ a, (S best).card≤(S a).card)
    (one : ∀ a p, p∈P → ∀ r, (row (S a) p r).card≤1) :
    (∃ a b, missed (S a) P b=∅) ↔ (S best).card≤P.card := by
  classical
  constructor
  · rintro ⟨a,b,h⟩
    have cap := sum_le_sum (fun p hp => one a p hp (b p))
    have w := window (S a) P b
    rw [h,card_empty,zero_add] at w
    exact (small a).trans (w.trans (by simpa using cap))
  · intro room
    obtain ⟨b,hit,_⟩ := ReparationProtegee687.finish (S best) P ∅
      (fun _ _ => by simpa [ReparationProtegee687.allowed] using room)
      (fun _ _ => ⟨0,by simp⟩)
    refine ⟨best,b,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro n hn
    obtain ⟨inside,clear⟩ := mem_filter.mp hn
    obtain ⟨p,hp,eqn⟩ := hit n inside
    exact clear p hp eqn

end MinimumMilieu687
#print axioms MinimumMilieu687.optimum
#print axioms MinimumMilieu687.completion
