import Mathlib.Tactic

namespace ReservePartagee47
open Finset

def rest (s : Finset ℕ) (ps : List ℕ) (a : ℕ → ℕ) :=
  s.filter fun n => ∀ p ∈ ps, n%p ≠ a p%p

/-- Either keep one unrestricted singleton in the budget, or commit
the current prime to a residue containing two or more remaining points. -/
def scan (primes : List ℕ) : ℕ → Finset ℕ → Bool :=
  primes.rec (fun k s => decide (s.card ≤ k)) fun p _ next k s =>
    next (k+1) s || (List.range p).any fun r =>
      decide (2 ≤ (s.filter fun n => n%p=r).card) &&
        next k (s.filter fun n => n%p≠r)

theorem accepts (ps : List ℕ) (k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ)
    (positive : ∀ p ∈ ps, 0 < p)
    (covered : (rest s ps a).card ≤ k) : scan ps k s = true := by
  induction ps generalizing s k with
  | nil => simpa [scan,rest] using covered
  | cons p ps ih =>
    let r := a p%p
    let G := s.filter fun n => n%p=r
    let T := s.filter fun n => n%p≠r
    have tailpos : ∀ q ∈ ps, 0<q := fun q hq => positive q (List.mem_cons_of_mem _ hq)
    have remain : rest T ps a = rest s (p::ps) a := by
      ext n
      simp [T,rest,r,and_assoc]
    by_cases multi : 2 ≤ G.card
    · have inside : r < p := Nat.mod_lt _ (positive p (by simp))
      have works := ih k T tailpos (remain ▸ covered)
      apply Bool.or_eq_true_iff.mpr (Or.inr ?_)
      apply List.any_eq_true.mpr
      exact ⟨r,List.mem_range.mpr inside,Bool.and_eq_true_iff.mpr ⟨decide_eq_true multi,works⟩⟩
    · have sub : rest s ps a ⊆ rest T ps a ∪ G := by
        intro n hn
        obtain ⟨hs,free⟩ := mem_filter.mp hn
        by_cases eq : n%p=r
        · exact mem_union_right _ (mem_filter.mpr ⟨hs,eq⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,eq⟩,free⟩)
      have bound := (card_le_card sub).trans (card_union_le ..)
      rw [remain] at bound
      exact Bool.or_eq_true_iff.mpr (Or.inl (ih (k+1) s tailpos (by omega)))

def early (H : ℕ) (a : Fin 2) (b : Fin 3) (c : Fin 5) :=
  (Icc 1 H).filter fun n => n%2≠a.val ∧ n%3≠b.val ∧ n%5≠c.val ∧
    n%7≠0 ∧ n%11≠0 ∧ n%13≠0 ∧ n%17≠0

def late := [19,23,29,31,37,41,43,47]

def witness : ℕ → ℕ
  | 19 => 8 | 23 => 4 | 29 => 16 | 31 => 2
  | 37 => 32 | 41 => 38 | 43 => 15 | 47 => 15 | _ => 0

theorem lower : rest (early 75 1 0 0) late witness = ∅ := by decide

section
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
-- Check the 30 branches independently so the kernel can release
-- each ground computation before checking the next profile.
private theorem leaf000 : scan late 0 (early 76 0 0 0) = false := by decide
private theorem leaf001 : scan late 0 (early 76 0 0 1) = false := by decide
private theorem leaf002 : scan late 0 (early 76 0 0 2) = false := by decide
private theorem leaf003 : scan late 0 (early 76 0 0 3) = false := by decide
private theorem leaf004 : scan late 0 (early 76 0 0 4) = false := by decide
private theorem leaf010 : scan late 0 (early 76 0 1 0) = false := by decide
private theorem leaf011 : scan late 0 (early 76 0 1 1) = false := by decide
private theorem leaf012 : scan late 0 (early 76 0 1 2) = false := by decide
private theorem leaf013 : scan late 0 (early 76 0 1 3) = false := by decide
private theorem leaf014 : scan late 0 (early 76 0 1 4) = false := by decide
private theorem leaf020 : scan late 0 (early 76 0 2 0) = false := by decide
private theorem leaf021 : scan late 0 (early 76 0 2 1) = false := by decide
private theorem leaf022 : scan late 0 (early 76 0 2 2) = false := by decide
private theorem leaf023 : scan late 0 (early 76 0 2 3) = false := by decide
private theorem leaf024 : scan late 0 (early 76 0 2 4) = false := by decide
private theorem leaf100 : scan late 0 (early 76 1 0 0) = false := by decide
private theorem leaf101 : scan late 0 (early 76 1 0 1) = false := by decide
private theorem leaf102 : scan late 0 (early 76 1 0 2) = false := by decide
private theorem leaf103 : scan late 0 (early 76 1 0 3) = false := by decide
private theorem leaf104 : scan late 0 (early 76 1 0 4) = false := by decide
private theorem leaf110 : scan late 0 (early 76 1 1 0) = false := by decide
private theorem leaf111 : scan late 0 (early 76 1 1 1) = false := by decide
private theorem leaf112 : scan late 0 (early 76 1 1 2) = false := by decide
private theorem leaf113 : scan late 0 (early 76 1 1 3) = false := by decide
private theorem leaf114 : scan late 0 (early 76 1 1 4) = false := by decide
private theorem leaf120 : scan late 0 (early 76 1 2 0) = false := by decide
private theorem leaf121 : scan late 0 (early 76 1 2 1) = false := by decide
private theorem leaf122 : scan late 0 (early 76 1 2 2) = false := by decide
private theorem leaf123 : scan late 0 (early 76 1 2 3) = false := by decide
private theorem leaf124 : scan late 0 (early 76 1 2 4) = false := by decide

private theorem reject : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5,
    scan late 0 (early 76 a b c) = false := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact leaf000
  · exact leaf001
  · exact leaf002
  · exact leaf003
  · exact leaf004
  · exact leaf010
  · exact leaf011
  · exact leaf012
  · exact leaf013
  · exact leaf014
  · exact leaf020
  · exact leaf021
  · exact leaf022
  · exact leaf023
  · exact leaf024
  · exact leaf100
  · exact leaf101
  · exact leaf102
  · exact leaf103
  · exact leaf104
  · exact leaf110
  · exact leaf111
  · exact leaf112
  · exact leaf113
  · exact leaf114
  · exact leaf120
  · exact leaf121
  · exact leaf122
  · exact leaf123
  · exact leaf124
end

theorem upper (a : Fin 2) (b : Fin 3) (c : Fin 5) (rows : ℕ → ℕ) :
    (rest (early 76 a b c) late rows).Nonempty := by
  apply card_pos.mp
  by_contra! h
  have accepted := accepts late 0 (early 76 a b c) rows (by decide) h
  simp [reject] at accepted

end ReservePartagee47
#print axioms ReservePartagee47.accepts
#print axioms ReservePartagee47.lower
#print axioms ReservePartagee47.upper
