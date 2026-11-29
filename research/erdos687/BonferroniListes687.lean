import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace BonferroniListes687
open Finset

/-- The jth intersection sum of the bad-prime events, over an
arbitrary finite sample of shifts or independent residue vectors. -/
def moment {α : Type*} (S : Finset α) (P : Finset ℕ) (bad : α → Finset ℕ) (j : ℕ) : ℤ :=
  ∑ J ∈ P.powersetCard j, ((S.filter fun t => J ⊆ bad t).card:ℤ)

theorem double_count {α : Type*} (S : Finset α) (P : Finset ℕ) (bad : α → Finset ℕ)
    (inside : ∀ t ∈ S, bad t ⊆ P) (j : ℕ) :
    moment S P bad j = ∑ t ∈ S, (((bad t).card.choose j):ℤ) := by
  classical
  unfold moment
  simp_rw [card_filter]
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have eq : ((P.powersetCard j).filter fun J => J ⊆ bad t) = (bad t).powersetCard j := by
    ext J
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (inside t ht),h.2⟩,h.1⟩⟩
  have h := congrArg (fun N : Finset (Finset ℕ) => (N.card:ℤ)) eq
  simp only [card_filter,card_powersetCard] at h
  push_cast at h
  exact h

theorem odd_bound {α : Type*} (S : Finset α) (P : Finset ℕ) (bad : α → Finset ℕ)
    (inside : ∀ t ∈ S, bad t ⊆ P) (k : ℕ) (odd : Odd k) :
    (∑ j ∈ range (k+1), (-1:ℤ)^j * moment S P bad j) ≤
      ((S.filter fun t => bad t=∅).card:ℤ) := by
  classical
  simp_rw [double_count S P bad inside,mul_sum]
  rw [sum_comm,card_filter]
  push_cast
  apply sum_le_sum
  intro t _
  cases h : (bad t).card with
  | zero =>
    have empty := card_eq_zero.mp h
    rw [sum_eq_single 0]
    · simp [empty]
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ m =>
    have ne : bad t ≠ ∅ := fun e => by simp [e] at h
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [ne,odd.neg_one_pow]

end BonferroniListes687
#print axioms BonferroniListes687.double_count
#print axioms BonferroniListes687.odd_bound
