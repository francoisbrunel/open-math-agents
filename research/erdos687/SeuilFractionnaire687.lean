import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SeuilFractionnaire687
open Finset

/-- A uniform choice on every unfixed prime survives every pointwise
fractional cover constraint, for any fixed profile and interval length. -/
theorem uniform (P K : Finset ℕ) (a : ℕ → ℕ) (n : ℕ)
    (enough : 1 ≤ ∑ p ∈ P \ K, (1 : ℚ) / p) :
    1 ≤ (∑ p ∈ P ∩ K, (if n % p = a p % p then (1 : ℚ) else 0)) +
      ∑ p ∈ P \ K, (1 : ℚ) / p := by
  have h : 0 ≤ ∑ p ∈ P ∩ K, (if n % p = a p % p then (1 : ℚ) else 0) :=
    sum_nonneg fun _ _ => by positivity
  linarith

private theorem small_cell {p : ℕ} (hp : 0 < p) (w : ℕ → ℚ)
    (total : ∑ r ∈ range p, w r = 1) : ∃ r < p, w r ≤ 1 / (p : ℚ) := by
  by_contra! h
  have strict : (∑ _r ∈ range p, (1 : ℚ) / p) < ∑ r ∈ range p, w r :=
    sum_lt_sum (fun r hr => (h r (mem_range.mp hr)).le) ⟨0,mem_range.mpr hp,h 0 hp⟩
  have nz : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [total, nz] at strict

/-- On a full primorial period arbitrary fractional choices cannot cover
after conditioning if the remaining reciprocal sum is below one. Every
fixed prime only needs one residue of zero mass. -/
theorem period_obstruction (P K : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p)
    (w : ℕ → ℕ → ℚ) (total : ∀ p ∈ P \ K, ∑ r ∈ range p, w p r = 1)
    (zero : ∀ p ∈ P ∩ K, ∃ r < p, w p r = 0)
    (short : ∑ p ∈ P \ K, (1 : ℚ) / p < 1) :
    ∃ n < ∏ p ∈ P, p, ∑ p ∈ P, w p (n % p) < 1 := by
  classical
  let u (p : ℕ) : ℚ := if p ∈ K then 0 else 1 / (p : ℚ)
  have least (p : ℕ) (hp : p ∈ P) : ∃ r < p, w p r ≤ u p := by
    by_cases fixed : p ∈ K
    · obtain ⟨r,hr,hw⟩ := zero p (mem_inter.mpr ⟨hp,fixed⟩)
      exact ⟨r,hr,by simp [hw,u,fixed]⟩
    · simpa [u,fixed] using small_cell (prime p hp).pos (w p) (total p (mem_sdiff.mpr ⟨hp,fixed⟩))
  let r (p : ℕ) := if hp : p ∈ P then (least p hp).choose else 0
  have spec (p : ℕ) (hp : p ∈ P) : r p < p ∧ w p (r p) ≤ u p := by
    simpa [r,hp] using (least p hp).choose_spec
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq ne => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne
  let T := Nat.chineseRemainderOfFinset r id P nz cop
  refine ⟨T, Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop, ?_⟩
  have cell (p : ℕ) (hp : p ∈ P) : (T : ℕ) % p = r p := by
    have congr : (T : ℕ) % p = r p % p := T.2 p hp
    rwa [Nat.mod_eq_of_lt (spec p hp).1] at congr
  calc
    _ ≤ ∑ p ∈ P, u p := sum_le_sum fun p hp => by rw [cell p hp]; exact (spec p hp).2
    _ = ∑ p ∈ P \ K, (1 : ℚ) / p := by
      rw [sdiff_eq_filter, sum_filter]
      exact sum_congr rfl fun p _ => by by_cases e : p ∈ K <;> simp [u,e]
    _ < 1 := short

end SeuilFractionnaire687
#print axioms SeuilFractionnaire687.uniform
#print axioms SeuilFractionnaire687.period_obstruction
