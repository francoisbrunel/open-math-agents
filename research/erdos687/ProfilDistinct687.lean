import TranslationBandes687

namespace ProfilDistinct687
open Finset TranslationBandes687
open scoped BigOperators

def reach (S P : Finset ℕ) (a : ℕ → ℕ) :=
  P.biUnion fun p => S.filter (fun n => n%p=a p%p)

theorem aligned (S P : Finset ℕ) (b : ℕ) : reach S P (fun _ => b) = covered S P b := by
  ext n
  simp [reach,covered]
  aesop

/-- For uniform fibers the lower bound for a single translate and the upper
bound over every assignment differ only by density and rounding errors. -/
theorem limits {H : ℕ} {S P : Finset ℕ} (hH : 0 < H)
    (inside : ∀ n ∈ S, n ≤ H) (pos : ∀ p ∈ P, 0 < p) (sep : separated H P)
    (c : ℝ) (upper : ∀ p ∈ P, ∀ b : ℕ,
      ((S.filter fun n => n%p=b%p).card:ℝ) ≤ c*((H/p:ℕ)+1:ℝ)) :
    (∃ b ∈ anchors H, S.card*weight H P ≤ H*(reach S P (fun _ => b)).card) ∧
    ∀ a : ℕ → ℕ, ((reach S P a).card:ℝ) ≤ c*((weight H P:ℝ)+P.card) := by
  constructor
  · simpa only [aligned] using packing hH inside pos sep
  · intro a
    have le := card_biUnion_le (s := P) (t := fun p => S.filter (fun n => n%p=a p%p))
    calc
      _ ≤ ∑ p ∈ P, ((S.filter fun n => n%p=a p%p).card:ℝ) := by exact_mod_cast le
      _ ≤ ∑ p ∈ P, c*((H/p:ℕ)+1:ℝ) := sum_le_sum (fun p hp => upper p hp (a p))
      _ = _ := by simp [← mul_sum,weight,sum_add_distrib]

end ProfilDistinct687

#print axioms ProfilDistinct687.limits
