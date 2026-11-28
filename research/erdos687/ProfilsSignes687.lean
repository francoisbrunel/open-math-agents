import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Prime witnesses for signed rational profiles with finitely many altered rows. -/
namespace ProfilsSignes687

theorem witness {q b : ℤ} {n g ell x : ℕ} {a : ℕ → ℕ} (errors : Finset ℕ)
    (value : (q*(n:ℤ)+b).natAbs = g*ell) (prime : ell.Prime) (large : x < ell)
    (aligned : ∀ p ≤ x, p.Prime → p ∉ errors → ¬ p ∣ g →
      q*(a p:ℤ)+b ≡ 0 [ZMOD (p:ℤ)])
    (allowed : ∀ p ≤ x, p.Prime → p ∈ errors ∨ p ∣ g → ¬ n ≡ a p [MOD p]) :
    ∀ p ≤ x, p.Prime → ¬ n ≡ a p [MOD p] := by
  intro p hx pp hit
  by_cases e : p ∈ errors
  · exact allowed p hx pp (Or.inl e) hit
  by_cases factor : p ∣ g
  · exact allowed p hx pp (Or.inr factor) hit
  have same := ((Int.natCast_modEq_iff.mpr hit).mul_left q).add_right b
  have divides : (p:ℤ) ∣ q*(n:ℤ)+b :=
    Int.modEq_zero_iff_dvd.mp (same.trans (aligned p hx pp e factor))
  have ab : p ∣ (q*(n:ℤ)+b).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr divides)
  rw [value] at ab
  obtain unit | eq := (Nat.dvd_prime prime).mp ((pp.dvd_mul.mp ab).resolve_left factor)
  · exact pp.ne_one unit
  · omega

theorem distinct_indices {q b : ℤ} {g t ell r n : ℕ}
    (hg : g.Prime) (ht : t.Prime) (ne : g ≠ t) (lt : g < r) (hr : r.Prime)
    (v : (q*(n:ℤ)+b).natAbs=g*ell) (w : (q*(n:ℤ)+b).natAbs=t*r) : False := by
  have dv : g ∣ t*r := by rw [← w,v]; exact dvd_mul_right _ _
  rcases hg.dvd_mul.mp dv with h | h
  · exact (Nat.dvd_prime ht).mp h |>.elim hg.ne_one ne
  · exact (Nat.dvd_prime hr).mp h |>.elim hg.ne_one (by omega)

end ProfilsSignes687
#print axioms ProfilsSignes687.witness
#print axioms ProfilsSignes687.distinct_indices
