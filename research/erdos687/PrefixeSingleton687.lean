import BandesPremieres687
import OriginePrefixe687

namespace PrefixeSingleton687
open BandesPremieres687 OriginePrefixe687

/-- Exact finite prime-counting decision for the prescribed prefix,
including the first length at which the unused primes run out. -/
theorem criterion {x z J : ℕ} (hz : 2 ≤ z) (zx : z ≤ x)
    (compositeRange : x+J ≤ z^2)
    (short : ∀ p ∈ x.primesLE \ z.primesLE, J ≤ 2*p) :
    Anchored x z x J ↔ (targets x J).card ≤ (x.primesLE \ z.primesLE).card := by
  classical
  constructor
  · rintro ⟨a,zero,cover⟩
    let P := x.primesLE \ z.primesLE
    let F (p : ℕ) := (targets x J).filter (fun n => n%p = a p%p)
    have sub : targets x J ⊆ P.biUnion F := by
      intro n hn
      obtain ⟨range,prime⟩ := Finset.mem_filter.mp hn
      obtain ⟨p,px,pp,hit⟩ := cover n range
      have large : ¬p ≤ z := by
        intro small
        rw [zero p small] at hit
        have div := Nat.modEq_zero_iff_dvd.mp hit
        obtain one | same := (Nat.dvd_prime prime).mp div
        · exact pp.ne_one one
        · have := (Finset.mem_Icc.mp range).1
          omega
      have member : p ∈ P := Finset.mem_sdiff.mpr
        ⟨Nat.mem_primesLE.mpr ⟨px,pp⟩,fun h => large (Nat.mem_primesLE.mp h).1⟩
      exact Finset.mem_biUnion.mpr ⟨p,member,Finset.mem_filter.mpr ⟨hn,hit⟩⟩
    have one (p) (hp : p ∈ P) : (F p).card ≤ 1 := by
      have pp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have large : ¬p ≤ z := fun h => (Finset.mem_sdiff.mp hp).2
        (Nat.mem_primesLE.mpr ⟨h,pp⟩)
      have cop := (Nat.coprime_primes Nat.prime_two pp).mpr (by omega)
      have data (n) (hn : n ∈ F p) :
          x+1 ≤ n ∧ n ≤ x+J ∧ n%2 = 1 ∧ n%p = a p%p := by
        obtain ⟨ht,hit⟩ := Finset.mem_filter.mp hn
        obtain ⟨hr,prime⟩ := Finset.mem_filter.mp ht
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
        have odd := prime.eq_two_or_odd
        exact ⟨lo,hi,by rcases odd with h|h <;> omega,hit⟩
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨ul,uh,u2,up⟩ := data u hu
      obtain ⟨vl,vh,v2,vp⟩ := data v hv
      have same := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨show u ≡ v [MOD 2] from u2.trans v2.symm,show u ≡ v [MOD p] from up.trans vp.symm⟩
      have shift : (x+1)+(u-(x+1)) ≡ (x+1)+(v-(x+1)) [MOD 2*p] := by
        rwa [show x+1+(u-(x+1)) = u by omega,show x+1+(v-(x+1)) = v by omega]
      have hJ := short p hp
      have eqn := (Nat.ModEq.add_left_cancel' (x+1) shift).eq_of_lt_of_lt (by omega) (by omega)
      omega
    calc
      _ ≤ (P.biUnion F).card := Finset.card_le_card sub
      _ ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum one
      _ = _ := by simp [P]
  · intro count
    apply anchored (by omega) zx compositeRange (Q := ∅) (t := 1)
      (G := fun _ => ∅) (b := fun _ => 0) <;> simp_all

end PrefixeSingleton687

#print axioms PrefixeSingleton687.criterion
