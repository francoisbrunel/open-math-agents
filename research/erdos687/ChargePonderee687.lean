import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ChargePonderee687

abbrev Table := List (ℕ × ℕ)

def load (p r : ℕ) : Table → ℕ
  | [] => 0
  | v :: vs => (if v.1 % p = r then v.2 else 0) + load p r vs

def total : Table → ℕ
  | [] => 0
  | v :: vs => v.2 + total vs

def bill (L : Table) (a : ℕ → ℕ) : Table → ℕ
  | [] => 0
  | q :: qs => load q.1 (a q.1 % q.1) L + bill L a qs

private theorem zero_if (p r : ℕ) (L : Table)
    (h : ∀ v ∈ L, v.1 % p ≠ r) : load p r L = 0 := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp [load, h v (by simp), ih (fun u hu => h u (by simp [hu]))]

theorem all_residues (L : Table) (p c : ℕ)
    (h : ∀ v ∈ L, load p (v.1 % p) L ≤ c) (r : ℕ) : load p r L ≤ c := by
  by_cases hit : ∃ v ∈ L, v.1 % p = r
  · obtain ⟨v,hv,eq⟩ := hit
    exact eq ▸ h v hv
  · rw [zero_if p r L (fun v hv eq => hit ⟨v,hv,eq⟩)]
    exact Nat.zero_le _

private theorem singleton_bill (v : ℕ × ℕ) (a : ℕ → ℕ) (P : Table)
    (h : ∃ q ∈ P, v.1 % q.1 = a q.1 % q.1) : v.2 ≤ bill [v] a P := by
  induction P with
  | nil => simp at h
  | cons q qs ih =>
    by_cases hit : v.1 % q.1 = a q.1 % q.1
    · simp [bill,load,hit]
    · have rest : ∃ u ∈ qs, v.1 % u.1 = a u.1 % u.1 := by
        obtain ⟨u,hu,eq⟩ := h
        exact ⟨u,(List.mem_cons.mp hu).resolve_left (fun e => hit (e ▸ eq)),eq⟩
      simpa [bill,load,hit] using ih rest

private theorem bill_cons (v : ℕ × ℕ) (L : Table) (a : ℕ → ℕ) (P : Table) :
    bill (v::L) a P = bill [v] a P + bill L a P := by
  induction P with
  | nil => rfl
  | cons q qs ih => simp only [bill,load,ih]; omega

theorem covered_weight (L P : Table) (a : ℕ → ℕ)
    (cover : ∀ v ∈ L, ∃ q ∈ P, v.1 % q.1 = a q.1 % q.1) :
    total L ≤ bill L a P := by
  induction L with
  | nil =>
    exact Nat.zero_le _
  | cons v vs ih =>
    rw [bill_cons]
    exact Nat.add_le_add (singleton_bill v a P (cover v (by simp)))
      (ih fun u hu => cover u (by simp [hu]))

theorem capacity (L P : Table) (a : ℕ → ℕ)
    (cap : ∀ q ∈ P, ∀ v ∈ L, load q.1 (v.1 % q.1) L ≤ q.2) :
    bill L a P ≤ total P := by
  induction P with
  | nil => rfl
  | cons q qs ih =>
    exact Nat.add_le_add (all_residues L q.1 q.2 (cap q (by simp)) _)
      (ih fun u hu => cap u (by simp [hu]))

end ChargePonderee687
#print axioms ChargePonderee687.covered_weight
#print axioms ChargePonderee687.capacity
