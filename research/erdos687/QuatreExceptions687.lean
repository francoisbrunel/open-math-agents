import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card

namespace QuatreExceptions687
open Finset

/-- The origin for the two anchors is 9, so all five signed test
positions are natural numbers. -/
private def sites : Bool → Finset ℕ
  | true => {6,8,12,18}
  | false => {0,6,8,12}

private theorem size (b : Bool) : (sites b).card = 4 := by cases b <;> decide

private theorem small_table : ∀ (p v : Fin 20) (b : Bool),
    p.val.Prime → v.val < p.val →
    (p.val = 2 → v.val = 1) → (p.val = 3 → v.val ≠ 0) →
    (p.val = 5 → (b = true ↔ v.val = 0)) →
    ((sites b).filter (fun n => n % p.val = v.val)).card ≤ 1 ∧
    (∀ n ∈ sites b, n % p.val = v.val → v.val ≠ 9 % p.val ∧ v.val ≠ 10 % p.val) := by
  decide +kernel

private theorem site_bounds (b : Bool) {n : ℕ} (h : n ∈ sites b) :
    n < 20 ∧ n ≠ 9 ∧ n ≠ 10 := by
  cases b <;> simp [sites] at h <;> omega

/-- Among the five sites -9,-3,-1,3,9 relative to the first anchor,
four distinct primes must deviate from both anchors when 2 stays
and 3 was moved. All other primes may choose their residues freely. -/
theorem four_exceptions (x : ℕ) (a : ℕ → ℕ) (parity : a 2 % 2 = 1)
    (moved : a 3 % 3 ≠ 0)
    (cover : ∀ n ∈ ({0,6,8,12,18} : Finset ℕ),
      ∃ p ∈ x.primesLE, n % p = a p % p) :
    4 ≤ (x.primesLE.filter fun p => a p % p ≠ 9 % p ∧ a p % p ≠ 10 % p).card := by
  classical
  let b := decide (a 5 % 5 = 0)
  let S := sites b
  let E := x.primesLE.filter fun p => a p % p ≠ 9 % p ∧ a p % p ≠ 10 % p
  let F (p : ℕ) := S.filter fun n => n % p = a p % p
  have localBound (p : ℕ) (hp : p ∈ x.primesLE) :
      (F p).card ≤ 1 ∧ (∀ n ∈ S, n % p = a p % p → p ∈ E) := by
    have prime := (Nat.mem_primesLE.mp hp).2
    by_cases small : p < 20
    · let i : Fin 20 := ⟨p,small⟩
      let v : Fin 20 := ⟨a p % p,(Nat.mod_lt _ prime.pos).trans small⟩
      have tab := small_table i v b prime (Nat.mod_lt _ prime.pos)
        (by intro h; change p = 2 at h; simpa [v,h] using parity)
        (by intro h; change p = 3 at h; simpa [v,h] using moved)
        (by intro h; change p = 5 at h; simp [v,h,b])
      exact ⟨tab.1,fun n hn h => mem_filter.mpr ⟨hp,tab.2 n hn h⟩⟩
    · have reduce (n : ℕ) (hn : n ∈ S) : n % p = n :=
        Nat.mod_eq_of_lt (by have := (site_bounds b hn).1; omega)
      have sub : F p ⊆ {a p % p} := by
        intro n hn
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
        exact mem_singleton.mpr ((reduce n h₁).symm.trans h₂)
      refine ⟨by simpa using card_le_card sub,?_⟩
      intro n hn hit
      have eq := (reduce n hn).symm.trans hit
      have bounds := site_bounds b hn
      exact mem_filter.mpr ⟨hp,by rw [Nat.mod_eq_of_lt (by omega : 9 < p),
        Nat.mod_eq_of_lt (by omega : 10 < p),←eq]; exact bounds.2⟩
  have within : S ⊆ ({0,6,8,12,18} : Finset ℕ) := by
    change sites b ⊆ _
    cases b <;> decide
  have sub : S ⊆ E.biUnion F := by
    intro n hn
    obtain ⟨p,hp,hit⟩ := cover n (within hn)
    exact mem_biUnion.mpr ⟨p,(localBound p hp).2 n hn hit,mem_filter.mpr ⟨hn,hit⟩⟩
  calc
    4 = S.card := (size b).symm
    _ ≤ (E.biUnion F).card := card_le_card sub
    _ ≤ ∑ p ∈ E, (F p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ E, 1 := sum_le_sum fun p hp => (localBound p (mem_filter.mp hp).1).1
    _ = E.card := by simp

end QuatreExceptions687
#print axioms QuatreExceptions687.four_exceptions
