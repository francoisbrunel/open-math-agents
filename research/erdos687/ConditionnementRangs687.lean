import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace ConditionnementRangs687
open Finset

/-- Score of a site after a cylinder restricts the possible values of
each row. On a nonempty cylinder the marginal is uniform on its list. -/
def score (P : Finset ℕ) (D : ℕ → Finset ℕ) (n : ℕ) : ℚ :=
  ∑ p ∈ P, if n%p ∈ D p then (1:ℚ)/(D p).card else 0

theorem cylinder (P T : Finset ℕ) (D : ℕ → Finset ℕ) (n : ℕ)
    (pos : ∀ p ∈ P, 0 < p) (full : ∀ p ∈ P \ T, D p=range p) :
    (∑ p ∈ P \ T, (1:ℚ)/p) ≤ score P D n := by
  classical
  unfold score
  calc
    _ = ∑ p ∈ P \ T, (if n%p ∈ D p then (1:ℚ)/(D p).card else 0) := by
      apply sum_congr rfl
      intro p hp
      have small := mem_range.mpr (Nat.mod_lt n (pos p (mem_sdiff.mp hp).1))
      simp [full p hp,small]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => by split_ifs <;> positivity)

/-- If the fixed rows miss n, the conditional score is exactly the
sum of the new marginal probabilities, for *any* conditional law. -/
theorem all_sites_force (Q : Finset ℕ) (w : ℕ → ℕ → ℚ) (S : Finset ℕ)
    (normalized : ∀ p ∈ Q, ∑ r ∈ range p, w p r = 1)
    (pos : ∀ p ∈ Q, 0 < p)
    (project : ∀ a : ℕ → ℕ, ∃ n ∈ S, ∀ p ∈ Q, n%p = a p%p)
    (cover : ∀ n ∈ S, (1:ℚ) ≤ ∑ p ∈ Q, w p (n%p)) :
    (1:ℚ) ≤ ∑ p ∈ Q, (1:ℚ)/p := by
  classical
  have low (p : ℕ) (hp : p∈Q) : ∃ r < p, w p r ≤ 1/(p:ℚ) := by
    by_contra! h
    have hpos : (0:ℚ)<p := by exact_mod_cast pos p hp
    have total : (∑ _r ∈ range p, (1:ℚ)/p) = 1 := by
      simp [Finset.sum_const, hpos.ne']
    have ne : (range p).Nonempty := ⟨0,mem_range.mpr (pos p hp)⟩
    have strict := sum_lt_sum_of_nonempty ne (fun r hr => h r (mem_range.mp hr))
    rw [total,normalized p hp] at strict
    exact (lt_irrefl _ strict)
  let a (p : ℕ) := if hp : p∈Q then (low p hp).choose else 0
  obtain ⟨n,hn,matchRows⟩ := project a
  apply (cover n hn).trans (sum_le_sum ?_)
  intro p hp
  obtain ⟨bound,price⟩ := (low p hp).choose_spec
  simpa only [matchRows p hp,a,dif_pos hp,Nat.mod_eq_of_lt bound] using price

end ConditionnementRangs687
#print axioms ConditionnementRangs687.cylinder
#print axioms ConditionnementRangs687.all_sites_force
