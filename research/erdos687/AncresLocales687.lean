import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace AncresLocales687
open Finset

/-- A prime row cannot agree with the anchor on a prime multiple if
the large prime exceeds the cutoff and the row does not divide the multiplier. -/
theorem different {n A d q p x : ℕ} (shape : n = A+d*q ∨ A = n+d*q)
    (hd : ¬ p ∣ d) (prime : q.Prime) (large : x < q)
    (small : p.Prime) (px : p ≤ x) : ¬ n ≡ A [MOD p] := by
  intro eq
  have divides : p ∣ d*q := by
    apply Nat.modEq_zero_iff_dvd.mp
    rcases shape with h|h
    · rw [h] at eq
      exact Nat.ModEq.add_left_cancel' A (by simpa using eq)
    · rw [h] at eq
      exact Nat.ModEq.add_left_cancel' n (by simpa using eq.symm)
  rcases small.dvd_mul.mp divides with pd|pq
  · exact hd pd
  · rcases (Nat.dvd_prime prime).mp pq with one|same
    · exact small.ne_one one
    · omega

/-- No displacement can occur in two distinct multiplier layers. -/
theorem unique_layer {d e q r : ℕ} (epos : 0 < e)
    (pq : q.Prime) (pr : r.Prime) (eqsmall : e < q) (same : d*q = e*r) :
    d = e ∧ q = r := by
  have dv : q ∣ e*r := same ▸ dvd_mul_left q d
  rcases pq.dvd_mul.mp dv with he|hr
  · have := Nat.le_of_dvd epos he
    omega
  · rcases (Nat.dvd_prime pr).mp hr with one|eq
    · exact (pq.ne_one one).elim
    · subst r
      exact ⟨Nat.eq_of_mul_eq_mul_right pq.pos same,rfl⟩

def moved (x z A : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  (x.primesLE \ z.primesLE).filter fun p => ¬ A ≡ b p [MOD p]

/-- Count uncovered witnesses and the exact load of rows that disagree
with the anchor, with arbitrary prescribed residues at all small primes. -/
theorem charge (x z A : ℕ) (W : Finset ℕ) (b : ℕ → ℕ)
    (early : ∀ n ∈ W, ∀ p ∈ z.primesLE, ¬ n ≡ b p [MOD p])
    (rays : ∀ n ∈ W, ∃ d q, (n = A+d*q ∨ A = n+d*q) ∧
      (∀ p, p.Prime → p ∣ d → p ≤ z) ∧ q.Prime ∧ x < q) :
    W.card ≤ (W.filter fun n => ∀ p ∈ x.primesLE, ¬ n ≡ b p [MOD p]).card +
      ∑ p ∈ moved x z A b, (W.filter fun n => n ≡ b p [MOD p]).card := by
  classical
  let U := W.filter fun n => ∀ p ∈ x.primesLE, ¬ n ≡ b p [MOD p]
  let F (p : ℕ) := W.filter fun n => n ≡ b p [MOD p]
  have sub : W ⊆ U ∪ (moved x z A b).biUnion F := by
    intro n hn
    by_cases free : ∀ p ∈ x.primesLE, ¬ n ≡ b p [MOD p]
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,free⟩)
    · push Not at free
      obtain ⟨p,hp,hit⟩ := free
      obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hp
      have after : z < p := by
        by_contra! h
        exact early n hn p (Nat.mem_primesLE.mpr ⟨h,pr⟩) hit
      obtain ⟨d,q,shape,hd,hq,big⟩ := rays n hn
      have distinct := different shape (fun divides => after.not_ge (hd p pr divides)) hq big pr px
      have label : p ∈ moved x z A b := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hp,fun H => after.not_ge (Nat.mem_primesLE.mp H).1⟩,
        fun aligned => distinct (hit.trans aligned.symm)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,label,mem_filter.mpr ⟨hn,hit⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

end AncresLocales687
#print axioms AncresLocales687.different
#print axioms AncresLocales687.unique_layer
#print axioms AncresLocales687.charge
