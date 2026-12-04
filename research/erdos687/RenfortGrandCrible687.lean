import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace RenfortGrandCrible687
open Finset

/-- In a truncated large-sieve denominator keep all small divisors and
all their products with exactly one medium prime. Each charge occurs once. -/
theorem lower (D E N : Finset ℕ) (w u g : ℕ → ℝ)
    (small : D ⊆ N) (positive : ∀ d ∈ D, 0 < d)
    (prime : ∀ q ∈ E, q.Prime) (apart : ∀ d ∈ D, ∀ q ∈ E, d < q)
    (fit : ∀ q ∈ E, ∀ d ∈ D, q*d ∈ N) (pos : ∀ n ∈ N, 0 ≤ g n)
    (base : ∀ d ∈ D, w d ≤ g d)
    (boost : ∀ q ∈ E, ∀ d ∈ D, u q*w d ≤ g (q*d)) :
    (1+∑ q ∈ E, u q)*(∑ d ∈ D, w d) ≤ ∑ n ∈ N, g n := by
  classical
  let F (q : ℕ) := D.image (q*·)
  have dis (q : ℕ) (hq : q ∈ E) (r : ℕ) (hr : r ∈ E) (ne : q ≠ r) :
      Disjoint (F q) (F r) := by
    rw [Finset.disjoint_left]
    intro n hn kn
    obtain ⟨d,hd,ed⟩ := mem_image.mp hn
    obtain ⟨e,he,ee⟩ := mem_image.mp kn
    have dv : q ∣ r*e := (ed.trans ee.symm) ▸ dvd_mul_right q d
    rcases (prime q hq).dvd_mul.mp dv with h|h
    · exact ne ((Nat.prime_dvd_prime_iff_eq (prime q hq) (prime r hr)).mp h)
    · exact (apart e he q hq).not_ge (Nat.le_of_dvd (positive e he) h)
  have separate : Disjoint D (E.biUnion F) := by
    rw [Finset.disjoint_left]
    intro n hn h
    obtain ⟨q,hq,hf⟩ := mem_biUnion.mp h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    exact (apart _ hn q hq).not_ge (Nat.le_mul_of_pos_right _ (positive d hd))
  have allFit : D ∪ E.biUnion F ⊆ N := by
    apply union_subset small
    intro n hn
    obtain ⟨q,hq,hf⟩ := mem_biUnion.mp hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    exact fit q hq d hd
  calc
    _ = (∑ d ∈ D, w d) + ∑ q ∈ E, ∑ d ∈ D, u q*w d := by
      rw [add_mul,one_mul,sum_mul]
      simp only [mul_sum]
    _ ≤ (∑ d ∈ D, g d) + ∑ q ∈ E, ∑ n ∈ F q, g n := by
      apply add_le_add (sum_le_sum base)
      apply sum_le_sum
      intro q hq
      rw [show F q = D.image (q*·) from rfl,sum_image]
      · exact sum_le_sum (boost q hq)
      · intro d _ e _ h
        exact Nat.eq_of_mul_eq_mul_left (prime q hq).pos h
    _ = ∑ n ∈ D ∪ E.biUnion F, g n := by
      rw [sum_union separate,sum_biUnion (fun q hq r hr ne => dis q hq r hr ne)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg allFit (fun n hn _ => pos n hn)

end RenfortGrandCrible687
#print axioms RenfortGrandCrible687.lower
