import ComposantesTardives687
import StockTriangles687
import Mathlib.NumberTheory.PrimeCounting
namespace Triangles1549_1579
open Finset ComposantesTardives687
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
def sites : Finset ℕ := {1,27883,46591,2311,30193,48901,463,19267,28741,2773,21577,31051}
def primes : Finset ℕ := {1549,1553,1559,1567,1571,1579}
def I := Finset.range 4
def part : ℕ → Finset ℕ
  | 0 => {1,27883,46591}
  | 1 => {2311,30193,48901}
  | 2 => {463,19267,28741}
  | 3 => {2773,21577,31051}
  | _ => ∅
def a : ℕ → ℕ
  | 1549 => 1
  | 1553 => 1
  | 1559 => 1380
  | 1567 => 463
  | 1571 => 463
  | 1579 => 319
  | _ => 0
def b : ℕ → ℕ
  | 1549 => 762
  | 1553 => 758
  | 1559 => 572
  | 1567 => 1206
  | 1571 => 1202
  | 1579 => 1050
  | _ => 0
def integral : ℕ → ℕ
  | 1549 => 1
  | 1553 => 1
  | 1559 => 572
  | 1567 => 463
  | 1571 => 463
  | 1579 => 1050
  | _ => 0
theorem fractional : ∀ n∈sites, (∑ p∈primes,
    ((if n%p=a p then 1 else 0)+(if n%p=b p then 1 else 0)))=(2:ℕ) := by decide +kernel
theorem integer_bound (f : ℕ → ℕ) : (primes.biUnion fun p => row sites p (f p)).card≤10 := by
  have h := by_atlas I primes sites part (by decide +kernel) (by decide +kernel) (by decide +kernel) f
  exact h.trans (by decide +kernel : I.card+primes.card≤10)
theorem attained : (primes.biUnion fun p => row sites p (integral p)).card=10 := by decide +kernel
theorem consecutive : (1579:ℕ).primesLE \ (1548:ℕ).primesLE=primes := by
  have interval : (1579:ℕ).primesLE \ (1548:ℕ).primesLE = (Icc 1549 1579).filter Nat.Prime := by
    ext n
    simp only [mem_sdiff,Nat.mem_primesLE,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hi,pr⟩,outside⟩
      have lo : 1549≤n := by
        by_contra! small
        exact outside ⟨by omega,pr⟩
      exact ⟨⟨lo,hi⟩,pr⟩
    · rintro ⟨⟨lo,hi⟩,pr⟩
      exact ⟨⟨hi,pr⟩,fun h => (by omega : False)⟩
  rw [interval]
  decide +kernel
theorem admissible : ∀ p : ℕ, p.Prime → ∃ r<p, ∀ n∈sites, n%p≠r := by
  apply StockTriangles687.admissible (K:=12) (by decide +kernel)
  exact of_decide_eq_true (by decide +kernel)
end Triangles1549_1579
#print axioms Triangles1549_1579.fractional
#print axioms Triangles1549_1579.integer_bound
#print axioms Triangles1549_1579.attained
#print axioms Triangles1549_1579.consecutive
#print axioms Triangles1549_1579.admissible
