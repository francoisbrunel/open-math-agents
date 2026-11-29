import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace ReparationCellules687
open Finset

def Integral (P : Finset ℕ) (D : ℕ → Finset ℕ) (T : Finset ℕ) :=
  ∃ a : ℕ → ℕ, (∀ p ∈ P, a p ∈ D p) ∧ ∀ n ∈ T, ∃ p ∈ P, n%p = a p

def Legal (P : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℚ) :=
  (∀ p ∈ P, ∀ r, 0 ≤ w p r ∧ w p r ≤ 1 ∧ (r ∉ D p → w p r = 0)) ∧
  (∀ p ∈ P, ∑ r ∈ D p, w p r = 1)

def score (P : Finset ℕ) (w : ℕ → ℕ → ℚ) (n : ℕ) := ∑ p ∈ P, w p (n%p)
def Fractional (P : Finset ℕ) (D : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∃ w, Legal P D w ∧ ∀ n ∈ S, 1 ≤ score P w n

theorem loss (P K : Finset ℕ) (D : ℕ → Finset ℕ) (w v : ℕ → ℕ → ℚ)
    (base : Legal P D w) (changed : Legal P D v) (sub : K ⊆ P)
    (same : ∀ p ∈ P, p ∉ K → v p = w p) (n : ℕ) :
    score P w n ≤ score P v n + K.card := by
  classical
  have diff (p : ℕ) (hp : p ∈ P) :
      w p (n%p) ≤ v p (n%p) + (if p∈K then (1:ℚ) else 0) := by
    by_cases hk : p ∈ K
    · have pos := (changed.1 p hp (n%p)).1
      have le := (base.1 p hp (n%p)).2.1
      simp only [if_pos hk]
      linarith
    · simp [hk,same p hp hk]
  have cost : (∑ p ∈ P, if p∈K then (1:ℚ) else 0) = K.card := by
    have same : P.filter (fun p => p∈K) = K := by
      ext p
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    rw [← sum_filter,same]
    simp
  have bound := sum_le_sum diff
  simpa only [score,sum_add_distrib,cost] using bound

/-- Fix one of the original covering rows for each exceptional point.
All other rows can keep their original marginals. -/
theorem repair (P S T : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℚ)
    (valid : Legal P D w) (localCover : Integral P D T)
    (reserve : ∀ n ∈ S, n ∉ T → (T.card:ℚ)+1 ≤ score P w n) :
    Fractional P D S := by
  classical
  obtain ⟨a,legal,cover⟩ := localCover
  choose owner owned hits using fun n : ↥T => cover n n.property
  let K := T.attach.image owner
  have sub : K ⊆ P := by
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact owned v
  have count : K.card ≤ T.card := by simpa [K] using (card_image_le (s:=T.attach) (f:=owner))
  let u (p r : ℕ) : ℚ := if p ∈ K then (if r=a p then 1 else 0) else w p r
  have good : Legal P D u := by
    constructor
    · intro p hp r
      by_cases hk : p ∈ K
      · by_cases hr : r=a p
        · subst r
          simp [u,hk,legal p hp]
        · simp [u,hk,hr]
      · simpa [u,hk] using valid.1 p hp r
    · intro p hp
      by_cases hk : p ∈ K
      · simp [u,hk,legal p hp]
      · simpa [u,hk] using valid.2 p hp
  refine ⟨u,good,?_⟩
  intro n hn
  by_cases ht : n ∈ T
  · let v : ↥T := ⟨n,ht⟩
    have hk : owner v ∈ K := mem_image.mpr ⟨v,mem_attach ..,rfl⟩
    have same : n % owner v = a (owner v) := hits v
    have one : u (owner v) (n%owner v) = 1 := by simp [u,hk,same]
    exact one ▸ (single_le_sum (f := fun p => u p (n%p))
      (fun p hp => (good.1 p hp _).1) (owned v))
  · have bound := loss P K D w u valid good sub (fun p _ hk => by simp [u,hk]) n
    have size : (K.card:ℚ) ≤ T.card := by exact_mod_cast count
    have room := reserve n hn ht
    unfold score at *
    linarith

/-- If all tests on fewer than k sites pass an integral check, every
fractional obstruction has at least k sites of score strictly below k. -/
theorem many_low (P S : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℚ) (k : ℕ)
    (valid : Legal P D w) (infeasible : ¬ Fractional P D S)
    (small : ∀ T ⊆ S, T.card < k → Integral P D T) :
    k ≤ (S.filter fun n => score P w n < (k:ℚ)).card := by
  classical
  by_contra! few
  let T := S.filter fun n => score P w n < (k:ℚ)
  apply infeasible (repair P S T D w valid (small T (filter_subset ..) few) ?_)
  intro n hn missed
  have high : (k:ℚ) ≤ score P w n := le_of_not_gt (fun low => missed (mem_filter.mpr ⟨hn,low⟩))
  have bound : T.card+1 ≤ k := few
  exact (by exact_mod_cast bound : (T.card:ℚ)+1 ≤ k).trans high

end ReparationCellules687
#print axioms ReparationCellules687.repair
#print axioms ReparationCellules687.many_low
