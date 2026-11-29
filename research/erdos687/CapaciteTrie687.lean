import ChargePonderee687

namespace CapaciteTrie687
open ChargePonderee687

/-- A sparse histogram. At a fork, the least significant bit chooses
the child. Every path has the common resolution used by the histogram. -/
inductive Tree where
  | empty
  | count (weight : ℕ)
  | fork (even odd : Tree)

def child (t : Tree) (bit : ℕ) : Tree :=
  match t with
  | .fork left right => if bit=0 then left else right
  | _ => .empty

def weight : Tree → ℕ
  | .count w => w
  | _ => 0

def peak : Tree → ℕ
  | .fork l r => max (peak l) (peak r)
  | .count w => w
  | .empty => 0

def get : ℕ → ℕ → Tree → ℕ
  | 0, _, t => weight t
  | d+1, i, t => get d (i/2) (child t (i%2))

def add : ℕ → ℕ → ℕ → Tree → Tree
  | 0, _, w, t => .count (w + weight t)
  | d+1, i, w, t =>
    if i%2=0 then .fork (add d (i/2) w (child t 0)) (child t 1)
    else .fork (child t 0) (add d (i/2) w (child t 1))

private theorem get_empty (d i : ℕ) : get d i .empty = 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => exact ih (i/2)

theorem get_le_peak (d i : ℕ) (t : Tree) : get d i t ≤ peak t := by
  induction d generalizing i t with
  | zero => cases t <;> simp [get,weight,peak]
  | succ d ih =>
    refine (ih (i/2) (child t (i%2))).trans ?_
    cases t with
    | fork l r => by_cases h : i%2=0 <;> simp [child,peak,h]
    | empty => rfl
    | count w => exact Nat.zero_le _

private theorem get_add (d i j w : ℕ) (t : Tree)
    (hi : i < 2^d) (hj : j < 2^d) :
    get d j (add d i w t) = (if i=j then w else 0) + get d j t := by
  induction d generalizing i j t with
  | zero =>
    have hi0 : i=0 := by simpa using hi
    have hj0 : j=0 := by simpa using hj
    have eq : i=j := hi0.trans hj0.symm
    simp [get,add,weight,eq]
  | succ d ih =>
    rw [pow_succ] at hi hj
    have li : i/2 < 2^d := by omega
    have lj : j/2 < 2^d := by omega
    have bi : i%2=0 ∨ i%2=1 := by omega
    have bj : j%2=0 ∨ j%2=1 := by omega
    rcases bi with ei|ei <;> rcases bj with ej|ej
    all_goals first
      | have eq : i/2=j/2 ↔ i=j := by omega
        simp [get,add,child,ei,ej,ih _ _ _ li lj,eq]
      | have ne : i≠j := by omega
        simp [get,add,child,ei,ej,ne]

def histogram (d p : ℕ) : Table → Tree
  | [] => .empty
  | v::vs => add d (v.1%p) v.2 (histogram d p vs)

private theorem lookup (d p r : ℕ) (L : Table) (hp : 0<p) (bound : p≤2^d) (hr : r<p) :
    get d r (histogram d p L) = load p r L := by
  induction L with
  | nil => exact get_empty d r
  | cons v vs ih =>
    rw [histogram,get_add _ _ _ _ _ ((Nat.mod_lt _ hp).trans_le bound) (hr.trans_le bound),ih,load]

theorem row_bound (d p c : ℕ) (L : Table) (hp : 0<p) (bound : p≤2^d)
    (h : peak (histogram d p L) ≤ c) (v : ℕ × ℕ) :
    load p (v.1%p) L ≤ c := by
  rw [← lookup d p _ L hp bound (Nat.mod_lt _ hp)]
  exact (get_le_peak ..).trans h

end CapaciteTrie687
#print axioms CapaciteTrie687.row_bound
