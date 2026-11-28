import MoyenneCollisions687

namespace RangsClasses687

/-- At different weight ranks the maximizing lists of residue classes
may differ. The resulting loss is bounded by the harmonic sum of the
ranks independently of the allowed number of classes. -/
theorem harmonic_cap {ι : Type*} (ranks : Finset ℕ) (chosen : ℕ → Finset ι)
    (entry : ℕ → ι → ℝ) (weight : ι → ℝ) (cap : ℝ)
    (rank_bound : ∀ j ∈ ranks, ∀ r ∈ chosen j,
      ((j:ℝ)+1) * entry j r ≤ weight r)
    (list_bound : ∀ j ∈ ranks, ∑ r ∈ chosen j, weight r ≤ cap) :
    ∑ j ∈ ranks, ∑ r ∈ chosen j, entry j r ≤
      (∑ j ∈ ranks, (1:ℝ)/((j:ℝ)+1))*cap := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have h := (Finset.sum_le_sum (rank_bound j hj)).trans (list_bound j hj)
  rw [← Finset.mul_sum] at h
  have pos : 0 < (j:ℝ)+1 := by positivity
  calc
    _ ≤ cap/((j:ℝ)+1) := (le_div_iff₀ pos).mpr (by rwa [mul_comm])
    _ = _ := by ring

end RangsClasses687

#print axioms RangsClasses687.harmonic_cap
