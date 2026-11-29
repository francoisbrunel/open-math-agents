import TrancheRiche687

namespace TranslationsIndependantes687
open Finset

/-- Translate an entire pattern by one of the allowed CRT shifts. Each
prime can forbid its own list of residues, including all sites in all
previous blocks. The chosen shift works for all sites and primes at once. -/
theorem avoids_all (A W K : ℕ) (S P : Finset ℕ) (forbid : ℕ → Finset ℕ)
    (units : ∀ p ∈ P, p.Coprime W)
    (budget : (∑ p ∈ P, S.card*(forbid p).card*(K/p+1)) < K+1) :
    ∃ i ≤ K, ∀ p ∈ P, ∀ s ∈ S, ∀ r ∈ forbid p, ¬ A+W*i+s ≡ r [MOD p] := by
  classical
  let F (p s r : ℕ) := TrancheRiche687.row (A+s) W K p r
  let bad (p : ℕ) := S.biUnion fun s => (forbid p).biUnion (F p s)
  have bound (p : ℕ) (hp : p ∈ P) :
      (bad p).card ≤ S.card*(forbid p).card*(K/p+1) := by
    calc
      _ ≤ ∑ s ∈ S, ((forbid p).biUnion (F p s)).card := card_biUnion_le
      _ ≤ ∑ _s ∈ S, (forbid p).card*(K/p+1) := by
        apply sum_le_sum
        intro s _
        calc
          _ ≤ ∑ r ∈ forbid p, (F p s r).card := card_biUnion_le
          _ ≤ ∑ _r ∈ forbid p, (K/p+1) := sum_le_sum fun r _ =>
            TrancheRiche687.row_capacity (A+s) W K p r (units p hp)
          _ = _ := by simp
      _ = _ := by simp [Nat.mul_assoc]
  have cap : (P.biUnion bad).card < (range (K+1)).card := by
    rw [card_range]
    exact (card_biUnion_le.trans (sum_le_sum bound)).trans_lt budget
  obtain ⟨i,hi,clear⟩ := not_subset.mp (fun sub => cap.not_ge (card_le_card sub))
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hi),?_⟩
  intro p hp s hs r hr hit
  apply clear (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨r,hr,?_⟩⟩⟩)
  exact mem_filter.mpr ⟨hi,by simpa only [Nat.add_right_comm A] using hit⟩

/-- A prime label active in two separately placed blocks would supply
an explicitly forbidden pair of congruent sites. -/
theorem disjoint_labels (S T P : Finset ℕ) (a : ℕ → ℕ)
    (apart : ∀ p ∈ P, ∀ s ∈ S, ∀ t ∈ T, ¬ s ≡ t [MOD p]) :
    Disjoint (P.filter fun p => ∃ s ∈ S, s ≡ a p [MOD p])
      (P.filter fun p => ∃ t ∈ T, t ≡ a p [MOD p]) := by
  apply disjoint_left.mpr
  intro p hs ht
  obtain ⟨hp,s,mems,one⟩ := mem_filter.mp hs
  obtain ⟨_,t,memt,two⟩ := mem_filter.mp ht
  exact apart p hp s mems t memt (one.trans two.symm)

end TranslationsIndependantes687
#print axioms TranslationsIndependantes687.avoids_all
#print axioms TranslationsIndependantes687.disjoint_labels
