import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace ParitePointsPrives687
open Finset

/-- In the even-parity squarefree model below x squared, the sites with
at most one owner through x are exactly 1 and the semiprimes that cross x. -/
theorem split {n x : ℕ} (sf : Squarefree n) (height : n < x*x)
    (even : Even n.primeFactors.card) :
    (n.primeFactors.filter (fun q => q≤x)).card ≤ 1 ↔
      n=1 ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≤x ∧ x<q ∧ n=p*q := by
  classical
  let A := n.primeFactors
  let L := A.filter fun q => q≤x
  let R := A.filter fun q => ¬q≤x
  have atMost : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra ne
    obtain ⟨ip,sp⟩ := mem_filter.mp hp
    obtain ⟨iq,sq⟩ := mem_filter.mp hq
    have pp := Nat.prime_of_mem_primeFactors ip
    have qq := Nat.prime_of_mem_primeFactors iq
    have d : p*q ∣ n := (pp.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors ip) (Nat.dvd_of_mem_primeFactors iq)
    have small := Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) d
    exact (not_lt_of_ge ((Nat.mul_le_mul (by omega : x≤p) (by omega : x≤q)).trans small)) height
  have count : L.card+R.card=A.card := card_filter_add_card_filter_not _
  constructor
  · intro h
    change L.card ≤ 1 at h
    by_cases unit : n=1
    · exact Or.inl unit
    have live : 0<A.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by
      have := sf.ne_zero
      omega))
    change Even A.card at even
    obtain ⟨k,hk⟩ := even
    obtain ⟨p,hp⟩ := card_eq_one.mp (by omega : L.card=1)
    obtain ⟨q,hq⟩ := card_eq_one.mp (by omega : R.card=1)
    have dataL := mem_filter.mp (show p∈L by simp [hp])
    have dataR := mem_filter.mp (show q∈R by simp [hq])
    have union : L∪R=A := by
      ext t
      by_cases h : t≤x <;> simp [L,R,h] <;> omega
    have dis : Disjoint L R := disjoint_left.mpr fun t ht h => (mem_filter.mp h).2 (mem_filter.mp ht).2
    have prod := Nat.prod_primeFactors_of_squarefree sf
    change (∏ r ∈ A, r)=n at prod
    rw [←union,prod_union dis,hp,hq] at prod
    exact Or.inr ⟨p,q,Nat.prime_of_mem_primeFactors dataL.1,
      Nat.prime_of_mem_primeFactors dataR.1,dataL.2,by omega,by simpa using prod.symm⟩
  · rintro (rfl | ⟨p,q,pp,qq,lp,rq,rfl⟩)
    · simp
    · rw [Nat.primeFactors_mul (Nat.Prime.ne_zero pp) (Nat.Prime.ne_zero qq),pp.primeFactors,qq.primeFactors]
      have nq : ¬q≤x := by omega
      simp [filter_insert,filter_singleton,lp,nq]

end ParitePointsPrives687
#print axioms ParitePointsPrives687.split
