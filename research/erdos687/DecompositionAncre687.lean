import AncresLocales687

namespace DecompositionAncre687
open Finset

/-- Below the square of the cutoff an uncovered displacement has at
most one large prime factor. All remaining factors must come from
small primes whose rows were changed away from the anchor. -/
theorem classify {n A v x w : ℕ} (b : ℕ → ℕ) (vpos : 0 < v) (limit : v ≤ x*x)
    (shape : n = A+v ∨ A = n+v)
    (free : ∀ p ∈ x.primesLE, ¬ n ≡ b p [MOD p])
    (aligned : ∀ p ∈ x.primesLE \ w.primesLE, A ≡ b p [MOD p]) :
    (∀ p, p.Prime → p ∣ v → p ≤ w ∧ ¬ A ≡ b p [MOD p]) ∨
    ∃ m q, v=m*q ∧ 0<m ∧ m≤x ∧ x<q ∧ q.Prime ∧
      ∀ p, p.Prime → p ∣ m → p ≤ w ∧ ¬ A ≡ b p [MOD p] := by
  have small (p) (pr : Nat.Prime p) (dv : p ∣ v) (px : p ≤ x) :
      p ≤ w ∧ ¬ A ≡ b p [MOD p] := by
    have zero := Nat.modEq_zero_iff_dvd.mpr dv
    have same : n ≡ A [MOD p] := by
      rcases shape with h|h
      · rw [h]
        simpa using zero.add_left A
      · rw [h]
        exact (by simpa using zero.add_left n : n+v ≡ n [MOD p]).symm
    have hp := Nat.mem_primesLE.mpr ⟨px,pr⟩
    have ne : ¬ A ≡ b p [MOD p] := fun e => free p hp (same.trans e)
    refine ⟨?_,ne⟩
    by_contra! late
    exact ne (aligned p (mem_sdiff.mpr ⟨hp,fun h => late.not_ge (Nat.mem_primesLE.mp h).1⟩))
  by_cases existsLarge : ∃ q, q.Prime ∧ q ∣ v ∧ x < q
  · obtain ⟨q,pq,⟨m,eq⟩,big⟩ := existsLarge
    have pos : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h,eq] at vpos
    have mx : m ≤ x := by
      by_contra! larger
      have prod := Nat.mul_lt_mul_of_pos_right big pos
      have monotone := Nat.mul_le_mul_left x larger.le
      rw [eq] at limit
      omega
    exact Or.inr ⟨m,q,eq.trans (Nat.mul_comm ..),pos,mx,big,pq,
      fun p pr dv => small p pr (dv.trans (eq ▸ dvd_mul_left m q)) ((Nat.le_of_dvd pos dv).trans mx)⟩
  · left
    intro p pr dv
    apply small p pr dv
    by_contra! big
    exact existsLarge ⟨p,pr,dv,big⟩

end DecompositionAncre687
#print axioms DecompositionAncre687.classify
