import DroitesTerminales687
import Mathlib.Tactic

namespace TranslationDroites687
open Finset

/-- A single common shift moves a small multiset of residues off a strip.
The site map need not be injective. The estimate also counts the exceptions
when the strip is too large to avoid entirely. -/
theorem average {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (S : Finset α) (v : α → G) (strip : Finset G) :
    ∃ t : G, Fintype.card G * (S.filter fun n => v n+t ∈strip).card ≤
      S.card*strip.card := by
  classical
  let bad (t : G) := (S.filter fun n => v n+t∈strip).card
  have per (n : α) : (∑ t : G, if v n+t∈strip then 1 else 0) = strip.card := by
    calc
      _ = ∑ t : G, if t∈strip then (1:ℕ) else 0 :=
        Equiv.sum_comp (Equiv.addLeft (v n)) (fun t => if t∈strip then (1:ℕ) else 0)
      _ = _ := by simp
  have total : (∑ t : G,bad t)=S.card*strip.card := by
    simp only [bad,card_filter]
    rw [sum_comm]
    simp [per]
  by_contra! h
  have strict := sum_lt_sum_of_nonempty (s:=(univ : Finset G)) univ_nonempty
    (f:=fun _ => S.card*strip.card) (g:=fun t => Fintype.card G*bad t) (fun t _ => h t)
  rw [← mul_sum (univ : Finset G) bad (Fintype.card G),total] at strict
  simpa using strict

theorem avoids {G α : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (S : Finset α) (v : α → G) (strip : Finset G)
    (small : S.card*strip.card<Fintype.card G) :
    ∃ t : G, ∀ n∈S,v n+t∉strip := by
  classical
  obtain ⟨t,ht⟩ := average S v strip
  refine ⟨t,fun n hn inside => ?_⟩
  have pos := card_pos.mpr (show (S.filter fun n => v n+t∈strip).Nonempty from
    ⟨n,mem_filter.mpr ⟨hn,inside⟩⟩)
  have h := Nat.mul_le_mul_left (Fintype.card G) (show 1≤_ from pos)
  omega

end TranslationDroites687
#print axioms TranslationDroites687.average
#print axioms TranslationDroites687.avoids
