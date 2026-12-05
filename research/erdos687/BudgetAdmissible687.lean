import BorneNative687
import TransfertAdmissible687

namespace BudgetAdmissible687
open Finset Transfert687 Progressions687 TransfertAdmissible687

noncomputable def retention (N p : ℕ) : ℚ :=
  (((range (N+1)).filter (fun q => q.Prime ∧ p ≤ q)).toList.map
    (fun q : ℕ => 1-1/(q:ℚ))).prod

theorem retention_pos (N p : ℕ) : 0 < retention N p := by
  apply List.prod_pos
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  have prime := (mem_filter.mp (mem_toList.mp hq)).2.1
  have h : (1:ℚ) < q := by exact_mod_cast prime.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℚ) < q)).mpr (by linarith))

/-- Every first-owner row has a numerical bound from fully admissible sets. -/
theorem first_charge (H p R : ℕ) (a : ℕ → ℕ) (hp : p.Prime)
    (cap : ∀ T ⊆ range (H/p+1), (∀ q, q.Prime → misses T q) → T.card ≤ R) :
    (charge (survivors (p-1) H a) a p : ℚ) ≤ R / retention (H/p+1) p := by
  have hpos := hp.pos
  obtain ⟨b,hb⟩ := charge_le_index_sieve (N := H) hp (show p-1<p by omega) a
  let S := siftedIndices (p-1) (H/p+1) b
  have inside : S ⊆ range (H/p+1) := filter_subset _ _
  have prior : ∀ q, q.Prime → q < p → misses S q := by
    intro q prime hq
    refine ⟨b q % q,Nat.mod_lt _ prime.pos,?_⟩
    intro n hn
    exact (mem_filter.mp hn).2 q (Nat.mem_primesLE.mpr ⟨by omega,prime⟩)
  have h := row_cap (H/p+1) p R S inside prior cap
  exact (show (charge (survivors (p-1) H a) a p:ℚ) ≤ (S.card:ℚ)
    by exact_mod_cast hb).trans ((le_div_iff₀ (retention_pos _ _)).mpr h)

/-- Assigning each prefix survivor its first covering prime makes the
finite stock inequality necessary for every genuine residue cover. -/
theorem cover_budget (x z H : ℕ) (a : ℕ → ℕ) (R : ℕ → ℕ)
    (cover : ∀ n ∈ Icc 1 H, ∃ p ≤ x, p.Prime ∧ n % p = a p % p)
    (cap : ∀ p ∈ x.primesLE \ z.primesLE, ∀ T ⊆ range (H/p+1),
      (∀ q, q.Prime → misses T q) → T.card ≤ R p) :
    ((survivors z H a).card:ℚ) ≤
      ∑ p ∈ x.primesLE \ z.primesLE, (R p:ℚ)/retention (H/p+1) p := by
  classical
  let B := x.primesLE \ z.primesLE
  let S := survivors z H a
  let row := fun p => (survivors (p-1) H a).filter (fun n => n % p = a p % p)
  have inc : S ⊆ B.biUnion row := by
    intro n hn
    obtain ⟨hI,avoid⟩ := mem_filter.mp hn
    let hit : ℕ → Prop := fun p => p ≤ x ∧ p.Prime ∧ n % p = a p % p
    have existsHit : ∃ p, hit p := cover n hI
    let p := Nat.find existsHit
    obtain ⟨px,prime,res⟩ : hit p := Nat.find_spec existsHit
    have late : p ∉ z.primesLE := fun hz => avoid p hz res
    refine mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨px,prime⟩,late⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hI,?_⟩,res⟩⟩
    intro q hq hres
    obtain ⟨hq0,hprime⟩ := Nat.mem_primesLE.mp hq
    have hp0 := prime.pos
    have lt : q < p := by omega
    exact Nat.find_min existsHit lt ⟨lt.le.trans px,hprime,hres⟩
  have cnt : S.card ≤ ∑ p ∈ B, (row p).card :=
    (card_le_card inc).trans card_biUnion_le
  calc
    (S.card:ℚ) ≤ ∑ p ∈ B, ((row p).card:ℚ) := by exact_mod_cast cnt
    _ ≤ _ := sum_le_sum fun p hp =>
      first_charge H p (R p) a (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2 (cap p hp)

/-- An explicit finite upper bound for the covering function itself. -/
theorem upper (x z H : ℕ) (R : ℕ → ℕ)
    (cap : ∀ p ∈ x.primesLE \ z.primesLE, ∀ T ⊆ range (H/p+1),
      (∀ q, q.Prime → misses T q) → T.card ≤ R p)
    (shortfall : ∀ a : ℕ → ℕ,
      (∑ p ∈ x.primesLE \ z.primesLE, (R p:ℚ)/retention (H/p+1) p) <
      ((survivors z H a).card:ℚ)) : Erdos687.Y x ≤ H-1 := by
  apply csSup_le
  · exact ⟨0,fun _ => 0,by simp⟩
  · intro y hy
    obtain ⟨a,ha⟩ := hy
    by_contra! h
    have hHy : H ≤ y := by omega
    have cover : ∀ n ∈ Icc 1 H, ∃ p ≤ x, p.Prime ∧ n % p = a p % p :=
      fun n hn => ha n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hHy⟩)
    exact (not_lt_of_ge (cover_budget x z H a R cover cap)) (shortfall a)

end BudgetAdmissible687
#print axioms BudgetAdmissible687.retention_pos
#print axioms BudgetAdmissible687.first_charge
#print axioms BudgetAdmissible687.cover_budget
#print axioms BudgetAdmissible687.upper
