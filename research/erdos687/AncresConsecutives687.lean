import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace AncresConsecutives687

def hit (x : ℕ) (shift : ℕ → Bool) (n : ℕ) : Prop :=
  ∃ p ∈ x.primesLE, n ≡ (if shift p then 1 else 0) [MOD p]

/-- With the adjacent anchors 0 and 1, the first positive missed
position is exactly the smallest prime assigned to 1. -/
theorem first_hole {x s : ℕ} (shift : ℕ → Bool) (hs : s ∈ x.primesLE)
    (moves : shift s = true)
    (first : ∀ p ∈ x.primesLE, p < s → shift p = false) :
    (¬ hit x shift s) ∧ ∀ n, 1 ≤ n → n < s → hit x shift n := by
  obtain ⟨sx,prime⟩ := Nat.mem_primesLE.mp hs
  have two := prime.two_le
  constructor
  · rintro ⟨p,hp,eq⟩
    have pr := (Nat.mem_primesLE.mp hp).2
    cases h : shift p with
    | false =>
      have dv : p ∣ s := Nat.modEq_zero_iff_dvd.mp (by simpa [h] using eq)
      rcases (Nat.dvd_prime prime).mp dv with one | same
      · exact pr.ne_one one
      · simp [same,moves] at h
    | true =>
      have eq' : 1 ≡ s [MOD p] := (show s ≡ 1 [MOD p] by simpa [h] using eq).symm
      have dv := (Nat.modEq_iff_dvd' (show 1 ≤ s by omega)).mp eq'
      have le := Nat.le_of_dvd (show 0 < s - 1 by omega) dv
      have no := first p hp (by omega)
      simp [h] at no
  · intro n lo hi
    by_cases hn : n = 1
    · exact ⟨s,hs,by simp [hn,moves,Nat.ModEq]⟩
    · have pr := Nat.minFac_prime hn
      have le := Nat.minFac_le (show 0 < n by omega)
      have mem := Nat.mem_primesLE.mpr (And.intro (show n.minFac ≤ x by omega) pr)
      have stay := first n.minFac mem (by omega)
      exact ⟨n.minFac,mem,by simpa [stay] using Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd n)⟩

/-- For unrestricted rows, at the first prime moved away from zero a
larger prime must take this precise normalized residue. -/
theorem larger_prime_at_first_change {x s : ℕ} (a : ℕ → ℕ)
    (hs : s.Prime) (nonzero : a s % s ≠ 0)
    (first : ∀ p ∈ x.primesLE, p < s → a p % p = 0)
    (covered : ∃ p ∈ x.primesLE, s % p = a p % p) :
    ∃ p ∈ x.primesLE, s < p ∧ a p % p = s := by
  obtain ⟨p,hp,hit⟩ := covered
  obtain lt | same | gt := lt_trichotomy p s
  · have divides : p ∣ s := Nat.dvd_of_mod_eq_zero (hit.trans (first p hp lt))
    rcases (Nat.dvd_prime hs).mp divides with one | equal
    · exact ((Nat.mem_primesLE.mp hp).2.ne_one one).elim
    · omega
  · subst p
    exact (nonzero (by simpa using hit.symm)).elim
  · exact ⟨p,hp,gt,by simpa [Nat.mod_eq_of_lt gt] using hit.symm⟩

/-- If parity stays at 0, covering -1 and every positive prime through
x forces two different rows outside the adjacent classes 0 and 1. -/
theorem two_exceptions {x : ℕ} (a : ℕ → ℕ) (parity : a 2 % 2 = 0)
    (negative : ∃ q ∈ x.primesLE, a q % q = q-1)
    (positives : ∀ s ∈ x.primesLE, ∃ p ∈ x.primesLE, s % p = a p % p) :
    ∃ q ∈ x.primesLE, ∃ p ∈ x.primesLE,
      q ≠ p ∧ 1 < a q % q ∧ 1 < a p % p := by
  obtain ⟨q,hq,minus⟩ := negative
  have qprime := (Nat.mem_primesLE.mp hq).2
  have qtwo := qprime.two_le
  have qne : q ≠ 2 := by
    intro eq
    subst q
    omega
  let moved := x.primesLE.filter fun j => a j % j ≠ 0
  have qmem : q ∈ moved := Finset.mem_filter.mpr ⟨hq,by omega⟩
  let s := moved.min' ⟨q,qmem⟩
  have smem : s ∈ moved := Finset.min'_mem _ _
  obtain ⟨hs,nonzero⟩ := Finset.mem_filter.mp smem
  have sprime := (Nat.mem_primesLE.mp hs).2
  have stwo := sprime.two_le
  have sne : s ≠ 2 := fun eq => nonzero (by simpa only [eq] using parity)
  have first : ∀ r ∈ x.primesLE, r < s → a r % r = 0 := by
    intro r hr less
    by_contra nz
    have rm : r ∈ moved := Finset.mem_filter.mpr ⟨hr,nz⟩
    exact (Finset.min'_le _ r rm).not_gt less
  obtain ⟨p,hp,larger,eq⟩ := larger_prime_at_first_change a sprime nonzero first (positives s hs)
  have sodd := sprime.eq_two_or_odd.resolve_left sne
  have podd := (Nat.mem_primesLE.mp hp).2.eq_two_or_odd.resolve_left (by omega)
  refine ⟨q,hq,p,hp,?_,by omega,by omega⟩
  intro same
  subst q
  omega

/-- The first moved prime also forces a different larger row to hit its
negative. The normalized residue on that row is exactly r-s. -/
theorem reflected_partner {x s : ℕ} (a : ℕ → ℕ) (hs : s.Prime)
    (nonzero : a s % s ≠ 0) (first : ∀ p ∈ x.primesLE, p < s → a p % p = 0)
    (negative : ∃ r ∈ x.primesLE, r ∣ a r % r + s) :
    ∃ r ∈ x.primesLE, s < r ∧ a r % r + s = r := by
  obtain ⟨r,hr,dv⟩ := negative
  have rp := (Nat.mem_primesLE.mp hr).2
  have lim := Nat.mod_lt (a r) rp.pos
  obtain lt | same | gt := lt_trichotomy r s
  · have divides : r ∣ s := by simpa [first r hr lt] using dv
    rcases (Nat.dvd_prime hs).mp divides with one | equal
    · exact (rp.ne_one one).elim
    · omega
  · subst r
    have divides : s ∣ a s % s := (Nat.dvd_add_iff_left (dvd_refl s)).mpr dv
    exact (nonzero (by simpa [Nat.mod_eq_of_lt lim] using Nat.mod_eq_zero_of_dvd divides)).elim
  · have pos := hs.pos
    have ge := Nat.le_of_dvd (show 0 < a r % r + s by omega) dv
    have dv' : r ∣ a r % r + s - r := Nat.dvd_sub dv (dvd_refl r)
    by_cases eq : a r % r + s = r
    · exact ⟨r,hr,gt,eq⟩
    · have := Nat.le_of_dvd (show 0 < a r % r + s - r by omega) dv'
      omega

/-- At an odd first moved prime s, the three targets -1, s and -s
force three distinct rows with residues outside 0 and 1. -/
theorem three_at_first_change {x s : ℕ} (a : ℕ → ℕ) (hs : s.Prime) (large : 2 < s)
    (nonzero : a s % s ≠ 0) (first : ∀ p ∈ x.primesLE, p < s → a p % p = 0)
    (minusOne : ∃ q ∈ x.primesLE, a q % q = q-1)
    (plus : ∃ p ∈ x.primesLE, s % p = a p % p)
    (minus : ∃ r ∈ x.primesLE, r ∣ a r % r + s) :
    ∃ q ∈ x.primesLE, ∃ p ∈ x.primesLE, ∃ r ∈ x.primesLE,
      q ≠ p ∧ q ≠ r ∧ p ≠ r ∧ 1 < a q % q ∧ 1 < a p % p ∧ 1 < a r % r := by
  obtain ⟨q,hq,h₁⟩ := minusOne
  obtain ⟨p,hp,sp,h₂⟩ := larger_prime_at_first_change a hs nonzero first plus
  obtain ⟨r,hr,sr,h₃⟩ := reflected_partner a hs nonzero first minus
  have qtwo := (Nat.mem_primesLE.mp hq).2.two_le
  have qge : s ≤ q := by
    by_contra! lt
    have := first q hq lt
    omega
  have sodd := hs.eq_two_or_odd.resolve_left (by omega)
  have podd := (Nat.mem_primesLE.mp hp).2.eq_two_or_odd.resolve_left (by omega)
  have rodd := (Nat.mem_primesLE.mp hr).2.eq_two_or_odd.resolve_left (by omega)
  refine ⟨q,hq,p,hp,r,hr,?_,?_,?_,by omega,by omega,by omega⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega

end AncresConsecutives687
#print axioms AncresConsecutives687.first_hole
#print axioms AncresConsecutives687.larger_prime_at_first_change
#print axioms AncresConsecutives687.two_exceptions
#print axioms AncresConsecutives687.reflected_partner
#print axioms AncresConsecutives687.three_at_first_change
