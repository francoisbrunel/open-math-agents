import ProfilsSignes687
import Mathlib.Data.Finset.Card

namespace TemoinsLineaires687
open Finset
open scoped BigOperators

theorem row_card (S : Finset ℕ) {l d : ℕ}
    (fits : ∀ n ∈ S, l ≤ n ∧ n ≤ l+d) (p r : ℕ) :
    (S.filter (fun n => n%p=r%p)).card ≤ d/p+1 := by
  classical
  rw [← Finset.card_range (d/p+1)]
  apply card_le_card_of_injOn (fun n : ℕ => (n-l)/p)
  · intro n hn
    have h := fits n (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-l ≤ d)))
  · intro n hn m hm heq
    obtain ⟨ns,nr⟩ := mem_filter.mp hn
    obtain ⟨ms,mr⟩ := mem_filter.mp hm
    have nl := (fits n ns).1
    have ml := (fits m ms).1
    have rem : (n-l) % p = (m-l) % p := Nat.ModEq.add_left_cancel' l
      (show l+(n-l) ≡ l+(m-l) [MOD p] by
        rw [show l+(n-l)=n by omega,show l+(m-l)=m by omega]
        exact nr.trans mr.symm)
    change (n-l)/p = (m-l)/p at heq
    have eq : n-l=m-l := calc
      _ = (n-l)%p+p*((n-l)/p) := (Nat.mod_add_div _ _).symm
      _ = (m-l)%p+p*((m-l)/p) := by rw [rem,heq]
      _ = _ := Nat.mod_add_div _ _
    omega

theorem late_budget {x g l d : ℕ} (k b : ℤ) (a : ℕ → ℕ)
    (W early late : Finset ℕ) (fits : ∀ n ∈ W, l ≤ n ∧ n ≤ l+d)
    (witness : ∀ n ∈ W, ∃ q, q.Prime ∧ x < q ∧ (k*(n:ℤ)+b).natAbs=g*q)
    (aligned : ∀ p ≤ x, p.Prime → p ∉ early ∪ late → ¬ p ∣ g →
      k*(a p:ℤ)+b ≡ 0 [ZMOD (p:ℤ)])
    (small : ∀ n ∈ W, ∀ p ≤ x, p.Prime → p ∈ early ∨ p ∣ g → ¬ n ≡ a p [MOD p])
    (covered : ∀ n ∈ W, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]) :
    W.card ≤ ∑ p ∈ late, (d/p+1) := by
  classical
  let row := fun p => W.filter (fun n => n%p=a p%p)
  have sub : W ⊆ late.biUnion row := by
    intro n hn
    by_contra h
    obtain ⟨q,pr,large,v⟩ := witness n hn
    obtain ⟨p,px,pp,hit⟩ := covered n hn
    apply ProfilsSignes687.witness (early ∪ late) v pr large aligned _ p px pp hit
    intro s sx sp he
    rcases he with union | divisor
    · rcases mem_union.mp union with e | f
      · exact small n hn s sx sp (Or.inl e)
      · exact fun hs => h (mem_biUnion.mpr ⟨s,f,mem_filter.mpr ⟨hn,hs⟩⟩)
    · exact small n hn s sx sp (Or.inr divisor)
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => row_card W fits p (a p)))

end TemoinsLineaires687
#print axioms TemoinsLineaires687.row_card
#print axioms TemoinsLineaires687.late_budget
