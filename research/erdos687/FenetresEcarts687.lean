import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace FenetresEcarts687
open Finset

/-- Sliding windows containing positions a and b, recorded by their
rightward offsets. The common-weight kernel is triangular. -/
theorem overlap (a b L : ℕ) (hab : a ≤ b) :
    ((Ico a (a+L)) ∩ (Ico b (b+L))).card = L-(b-a) := by
  have eq : (Ico a (a+L)) ∩ (Ico b (b+L)) = Ico b (a+L) := by
    ext n
    simp only [mem_inter,mem_Ico]
    omega
  rw [eq,Nat.card_Ico]
  omega

/-- Collision energy for finitely many window labels. This inequality
keeps the diagonal and every overlap with its exact multiplicity. -/
theorem energy {α β : Type*} [DecidableEq β] (S : Finset α) (C : Finset β)
    (tags : α → Finset β) {L : ℕ}
    (inside : ∀ n ∈ S, tags n ⊆ C) (size : ∀ n ∈ S, (tags n).card = L) :
    (S.card * L)^2 ≤ C.card * ∑ n ∈ S, ∑ m ∈ S, (tags n ∩ tags m).card := by
  classical
  let hit (w : β) (n : α) : ℕ := if w ∈ tags n then 1 else 0
  let load (w : β) := ∑ n ∈ S, hit w n
  have sumHit (n : α) (hn : n ∈ S) : ∑ w ∈ C, hit w n = L := by
    have e : C.filter (fun w => w ∈ tags n) = tags n := by
      ext w
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside n hn h,h⟩⟩
    simpa only [hit, ← card_filter, e] using size n hn
  have total : ∑ w ∈ C, load w = S.card * L := by
    unfold load
    rw [sum_comm]
    calc
      _ = ∑ _n ∈ S, L := sum_congr rfl sumHit
      _ = _ := by simp
  have cross (n m : α) (hn : n ∈ S) :
      ∑ w ∈ C, hit w n * hit w m = (tags n ∩ tags m).card := by
    have e : C.filter (fun w => w ∈ tags n ∧ w ∈ tags m) = tags n ∩ tags m := by
      ext w
      exact ⟨fun h => mem_inter.mpr (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨inside n hn (mem_inter.mp h).1,mem_inter.mp h⟩⟩
    rw [← e,card_filter]
    apply sum_congr rfl
    intro w hw
    by_cases u : w ∈ tags n <;> by_cases v : w ∈ tags m <;> simp [hit,u,v]
  have moment : ∑ w ∈ C, load w ^ 2 = ∑ n ∈ S, ∑ m ∈ S, (tags n ∩ tags m).card := by
    simp only [load, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [sum_comm]
    exact sum_congr rfl (fun m hm => by simpa only [mul_comm] using cross n m hn)
  rw [← total,← moment]
  exact sq_sum_le_card_mul_sum_sq

end FenetresEcarts687
#print axioms FenetresEcarts687.overlap
#print axioms FenetresEcarts687.energy
