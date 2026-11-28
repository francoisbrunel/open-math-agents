import AncresLocales687

namespace ProprietairesPaire687

/-- Outside the early support, the label is the unique prime at
which both ends of a multiplier pair can lie in the same class. -/
theorem unique_label {u m p d w : ℕ} (prime : p.Prime) (owner : d.Prime)
    (after : w < d) (three : 3 ≤ w)
    (support : ∀ r, r.Prime → r ∣ m → r ≤ w)
    (both : u + 6*m*p ≡ u [MOD d]) : d=p := by
  have zero : 6*m*p ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' u (by simpa using both)
  rcases owner.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp zero) with earlier|last
  · rcases owner.dvd_mul.mp earlier with six|small
    · have le := Nat.le_of_dvd (by decide : 0<6) six
      have four : 4≤d := by omega
      interval_cases d <;> norm_num at *
    · have := support d owner small
      omega
  · exact ((Nat.dvd_prime prime).mp last).resolve_left owner.ne_one

/-- Avoid the original chosen class at the label. In an arbitrary
full cover the two endpoints must then have different owners. -/
theorem separate {u m p w : ℕ} (a : ℕ → ℕ) (prime : p.Prime) (three : 3≤w)
    (support : ∀ r, r.Prime → r ∣ m → r ≤ w)
    (early : ∀ d, d.Prime → d≤w → ¬ u ≡ a d [MOD d])
    (forbid : ¬ u ≡ a p [MOD p])
    {d e : ℕ} (pd : d.Prime) (first : u ≡ a d [MOD d])
    (second : u+6*m*p ≡ a e [MOD e]) : d≠e := by
  rintro rfl
  have after : w<d := lt_of_not_ge fun h => early d pd h first
  have eq := unique_label prime pd after three support (second.trans first.symm)
  exact forbid (eq ▸ first)

/-- In any complete assignment of owners, two different owners for
each pair consume two slots. A row can own at most one end per pair
and is also limited by its independent arithmetic capacity. -/
theorem capacity {ι : Type*} (M : Finset ι) (P : Finset ℕ)
    (first second : ι → ℕ) (cap : ℕ → ℕ)
    (frow : ∀ i ∈ M, first i ∈ P) (srow : ∀ i ∈ M, second i ∈ P)
    (distinct : ∀ i ∈ M, first i ≠ second i)
    (bound : ∀ p ∈ P, (M.filter fun i => first i=p).card +
      (M.filter fun i => second i=p).card ≤ cap p) :
    2*M.card ≤ ∑ p ∈ P, min M.card (cap p) := by
  classical
  have total₁ := Finset.card_eq_sum_card_fiberwise frow
  have total₂ := Finset.card_eq_sum_card_fiberwise srow
  calc
    2*M.card = (∑ p ∈ P, (M.filter fun i => first i=p).card) +
        (∑ p ∈ P, (M.filter fun i => second i=p).card) := by omega
    _ = _ := (Finset.sum_add_distrib).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      apply le_min _ (bound p hp)
      have dis : Disjoint (M.filter fun i => first i=p) (M.filter fun i => second i=p) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact distinct i (Finset.mem_filter.mp hi).1
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      rw [← Finset.card_union_of_disjoint dis]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))

end ProprietairesPaire687
#print axioms ProprietairesPaire687.unique_label
#print axioms ProprietairesPaire687.separate
#print axioms ProprietairesPaire687.capacity
