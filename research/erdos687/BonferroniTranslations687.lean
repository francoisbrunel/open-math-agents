import BonferroniListes687
namespace BonferroniTranslations687
open Finset BonferroniListes687

/-- The complementary truncation on either the original shift interval
or a single protected-residue subsequence. -/
theorem even_bound {α : Type*} (S : Finset α) (P : Finset ℕ) (bad : α → Finset ℕ)
    (inside : ∀ t ∈ S, bad t ⊆ P) (k : ℕ) (even : Even k) :
    ((S.filter fun t => bad t=∅).card:ℤ) ≤
      ∑ j ∈ range (k+1), (-1:ℤ)^j * moment S P bad j := by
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
    simp [ne,even.neg_one_pow]

/-- Conditioning on all early exclusions multiplies the later
single-residue frequency by at most four under the two density bounds. -/
theorem conditional_ratio {M N A B v p : ℝ} (n : 0 < N) (a : 0 < A)
    (vv : 0 < v) (pp : 0 < p) (whole : N*v/2 ≤ A)
    (part : B ≤ 2*M*v) (length : M ≤ N/p) :
    B/A ≤ 4/p := by
  apply (div_le_div_iff₀ a pp).mpr
  have cp := (le_div_iff₀ pp).mp length
  have h1 := mul_le_mul_of_nonneg_right part pp.le
  have h2 := mul_le_mul_of_nonneg_right cp (by positivity : 0≤2*v)
  nlinarith only [h1,h2,whole]

end BonferroniTranslations687
#print axioms BonferroniTranslations687.even_bound
#print axioms BonferroniTranslations687.conditional_ratio
