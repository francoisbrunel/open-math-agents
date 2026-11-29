import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace RayonUnite687
open Finset

def good (x r : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ n ∈ Icc 1 (2*r+1), (∀ p ∈ x.primesLE, n%p≠a p%p) ↔ n=r+1

theorem translate_iff (n a d p : ℕ) (pos : 0<p) :
    n ≡ a+(p-d%p) [MOD p] ↔ d+n ≡ a [MOD p] := by
  have neg : (p-d%p)+d ≡ 0 [MOD p] := by
    calc
      _ ≡ (p-d%p)+(d%p) [MOD p] := (Nat.mod_modEq d p).symm.add_left _
      _ = p := Nat.sub_add_cancel (Nat.mod_lt d pos).le
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  have cancel : d+(a+(p-d%p)) ≡ a [MOD p] := by
    calc
      _ = a+((p-d%p)+d) := by omega
      _ ≡ a+0 [MOD p] := neg.add_left a
      _ = a := Nat.add_zero a
  exact ⟨fun h => (h.add_left d).trans cancel,fun h =>
    Nat.ModEq.add_left_cancel' d (h.trans cancel.symm)⟩

theorem from_single {x H c r : ℕ} (left : r<c) (right : c+r≤H) (a : ℕ → ℕ)
    (only : ∀ m ∈ Icc 1 H, (∀ p ∈ x.primesLE, m%p≠a p%p) ↔ m=c) : good x r := by
  let d := c-(r+1)
  refine ⟨fun p => a p+(p-d%p),?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have inside : d+n ∈ Icc 1 H := mem_Icc.mpr (by dsimp [d]; omega)
  have shift : d+n=c ↔ n=r+1 := by dsimp [d]; omega
  rw [← shift,← only _ inside]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact not_congr (translate_iff n (a p) d p (Nat.mem_primesLE.mp hp).2.pos)

theorem first_half {x r : ℕ} (h : good x r) :
    ∃ a : ℕ → ℕ, ∀ n ∈ Icc 1 r, ∃ p ∈ x.primesLE, n%p=a p%p := by
  obtain ⟨a,only⟩ := h
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  by_contra! none
  have eqn := (only n (mem_Icc.mpr ⟨lo,by omega⟩)).mp none
  omega

end RayonUnite687
#print axioms RayonUnite687.translate_iff
#print axioms RayonUnite687.from_single
#print axioms RayonUnite687.first_half
