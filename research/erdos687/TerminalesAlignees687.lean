import EsperanceMultiplicative687

namespace TerminalesAlignees687
open Finset

/-- Sites hit by a late zero row and missed by all early rows. -/
def hits (E P : Finset ℕ) (H : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun n => (∃ p ∈ P, p ∣ n) ∧ ∀ q ∈ E, n % q ≠ a q % q

/-- Above the cofactor cutoff, a zero early row removes no eligible site.
Hence every assignment on the low primes attains its largest possible hit
set by taking zero on all remaining early primes. -/
theorem truncate (E P : Finset ℕ) (H B : ℕ) (a : ℕ → ℕ)
    (primeE : ∀ q ∈ E, q.Prime) (primeP : ∀ p ∈ P, p.Prime)
    (dis : Disjoint E P) (small : ∀ p ∈ P, H / p ≤ B) :
    hits E P H (fun q => if q ≤ B then a q else 0) =
      hits (E.filter (· ≤ B)) P H a ∧
    hits E P H a ⊆ hits (E.filter (· ≤ B)) P H a := by
  constructor
  · ext n
    constructor
    · intro hn
      obtain ⟨bounds,late,free⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨bounds,late,fun q hq => by
        obtain ⟨he,hb⟩ := mem_filter.mp hq
        simpa [hb] using free q he⟩
    · intro hn
      obtain ⟨bounds,⟨p,hp,m,eqn⟩,free⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨bounds,⟨p,hp,m,eqn⟩,?_⟩
      intro q hq
      by_cases hb : q ≤ B
      · simpa [hb] using free q (mem_filter.mpr ⟨hq,hb⟩)
      simp only [hb,if_false,Nat.zero_mod]
      intro hit
      obtain ⟨lo,hi⟩ := mem_Icc.mp bounds
      have pd := primeP p hp
      have qd := primeE q hq
      have hm : 0 < m := by
        by_contra! h
        simp [eqn,show m=0 by omega] at lo
      have mb := (Nat.le_div_iff_mul_le pd.pos).mpr
        (show m*p ≤ H by simpa [eqn,Nat.mul_comm] using hi)
      have dv := Nat.dvd_of_mod_eq_zero hit
      rw [eqn] at dv
      rcases qd.dvd_mul.mp dv with d | d
      · have same := (Nat.prime_dvd_prime_iff_eq qd pd).mp d
        exact (Finset.disjoint_left.mp dis hq) (same ▸ hp)
      · exact hb ((Nat.le_of_dvd hm d).trans (mb.trans (small p hp)))
  · intro n hn
    obtain ⟨bounds,late,free⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨bounds,late,fun q hq => free q (mem_filter.mp hq).1⟩

/-- For a multiplier kept at its own prime, another middle prime can
remove only one congruence class of terminal factors. -/
theorem slice (P M : Finset ℕ) (l : ℕ) (a cap : ℕ → ℕ)
    (active : a l % l ≠ 0)
    (cop : ∀ q ∈ M, q ≠ l → q.Coprime l)
    (limit : ∀ q ∈ M, q ≠ l → ∀ r ∈ P,
      (P.filter (fun p => p % q = r % q)).card ≤ cap q) :
    P.card ≤ (P.filter (fun p => ∀ q ∈ M, (l*p) % q ≠ a q % q)).card +
      ∑ q ∈ M.erase l, cap q := by
  classical
  let bad (q : ℕ) := P.filter (fun p => (l*p) % q = a q % q)
  have localBound (q : ℕ) (hq : q ∈ M.erase l) : (bad q).card ≤ cap q := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    by_cases has : (bad q).Nonempty
    · obtain ⟨r,hr⟩ := has
      obtain ⟨inside,er⟩ := mem_filter.mp hr
      refine (card_le_card (t := P.filter (fun p => p % q = r % q)) ?_).trans
        (limit q mem ne r inside)
      intro p hp
      obtain ⟨inP,ep⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨inP,Nat.ModEq.cancel_left_of_coprime (cop q mem ne) (ep.trans er.symm)⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp has]
  have sub : P ⊆ P.filter (fun p => ∀ q ∈ M, (l*p) % q ≠ a q % q) ∪
      (M.erase l).biUnion bad := by
    intro p hp
    by_cases survives : ∀ q ∈ M, (l*p) % q ≠ a q % q
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,survives⟩)
    · push Not at survives
      obtain ⟨q,hq,eqn⟩ := survives
      have ne : q ≠ l := by
        rintro rfl
        exact active (by simpa using eqn.symm)
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨ne,hq⟩,mem_filter.mpr ⟨hp,eqn⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum localBound)) _))

end TerminalesAlignees687
#print axioms TerminalesAlignees687.truncate
#print axioms TerminalesAlignees687.slice
