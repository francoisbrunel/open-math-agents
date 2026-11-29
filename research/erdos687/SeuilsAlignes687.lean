import Mathlib.Tactic

namespace SeuilsAlignes687
open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def freq (v : ι → ℕ) (j : ℕ) := (univ.filter fun i => j<v i).card

theorem layers (v : ι → ℕ) (K : ℕ) (bound : ∀ i,v i≤K) :
    ∑ j∈range K, freq v j=∑ i,v i := by
  classical
  simp only [freq,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter]
  have eqn : (range K).filter (fun j => j<v i)=range (v i) := by
    ext j
    simp only [mem_filter,mem_range]
    have hi := bound i
    omega
  exact eqn ▸ card_range _

/-- If a common residue exceeds the mean by more than K times the
allowed discrepancy, a single threshold detects it. The densities
on the right are the actual marginal densities, not a model. -/
theorem threshold {p K excess : ℕ} (v : Fin p → ι → ℕ) (r : Fin p)
    (bound : ∀ s i, v s i≤K)
    (bias : (∑ s,∑ i,v s i)+K*excess < p*∑ i,v r i) :
    ∃ j∈range K, (∑ s,freq (v s) j)+excess<p*freq (v r) j := by
  classical
  by_contra! no
  have cmp := sum_le_sum no
  rw [←mul_sum,layers (v r) K (bound r),sum_add_distrib,sum_comm] at cmp
  simp [layers _ K (bound _)] at cmp
  omega

end SeuilsAlignes687
#print axioms SeuilsAlignes687.layers
#print axioms SeuilsAlignes687.threshold
