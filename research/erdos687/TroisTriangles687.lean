import TrancheRiche687

namespace TroisTriangles687
open Finset

def sites : Finset ℕ := {1,2,3,2387,2388,2389,3604,3605,3606}
def primes : Finset ℕ := {1193,1201,1213,1217,1223}
def capacity (p : ℕ) := if p ∈ ({1193,1201,1217} : Finset ℕ) then 2 else 1
def row (p a : ℕ) := sites.filter fun n => n ≡ a [MOD p]

private theorem atlas : ∀ p ∈ primes, ∀ n ∈ sites, (row p n).card ≤ capacity p := by
  decide +kernel

theorem row_bound (p a : ℕ) (hp : p ∈ primes) : (row p a).card ≤ capacity p := by
  classical
  by_cases h : (row p a).Nonempty
  · obtain ⟨n,hn⟩ := h
    obtain ⟨ns,na⟩ := mem_filter.mp hn
    have sub : row p a ⊆ row p n := by
      intro i hi
      obtain ⟨hs,ha⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hs,ha.trans na.symm⟩
    exact (card_le_card sub).trans (atlas p hp n ns)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem eight_at_most (a : ℕ → ℕ) :
    (primes.biUnion fun p => row p (a p)).card ≤ 8 := by
  calc
    _ ≤ ∑ p ∈ primes, (row p (a p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ primes, capacity p := sum_le_sum fun p hp => row_bound p (a p) hp
    _ = 8 := by decide +kernel

def witness : ℕ → ℕ
  | 1193 => 1
  | 1201 => 2
  | 1217 => 2389
  | 1213 => 3604
  | _ => 2388

theorem eight_attained :
    sites \ (primes.biUnion fun p => row p (witness p)) = {3} := by decide +kernel

end TroisTriangles687
#print axioms TroisTriangles687.row_bound
#print axioms TroisTriangles687.eight_at_most
#print axioms TroisTriangles687.eight_attained
