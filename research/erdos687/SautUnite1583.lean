import ChargesFenetres687
import Plein1583_6275

namespace SautUnite1583
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev a := Plein1583_6275.At250.residue
def orig (n : ℕ) := if n≤3092 then n else n+1
def back (m : ℕ) := if m≤3092 then m else m-1
def sites : Finset ℕ := {212,644,1214,1772,2262,2430,2784,2816,2870,3054,3092,3329,
  3665,4259,4769,5359,5491,5869,5921,6035,6211,6233,6271,6275}
def labels : Finset ℕ := {1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583}

private theorem inRange : ∀ p∈labels,1494≤p ∧ p≤1583 := by decide +kernel
private def divisor (j : ℕ) := (0x420c20424c20c22c20420c20421420c21c20420c21420420c20421c20c20425c20c27421420c20422c20c21420420c21c29420c24420420c22c21420c24c20420c2142 >>> (6*j)) % 64
private theorem factors : ∀ j : Fin 90, let n := 1494+j.val
    n∈labels ∨ (1<divisor j ∧ divisor j<n ∧ n%divisor j=0) := by decide +kernel
private theorem listedPrime (p : ℕ) (hp : p∈labels) : p.Prime := by
  simp [labels] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem localPrime (j : Fin 90) : (1494+j.val).Prime ↔ 1494+j.val∈labels := by
  constructor
  · intro pr
    rcases factors j with h|⟨lo,hi,dv⟩
    · exact h
    · have cases := pr.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero dv)
      omega
  · exact listedPrime _

theorem band : labels=(1583:ℕ).primesLE\(1493:ℕ).primesLE := by
  ext p
  simp only [mem_sdiff,Nat.mem_primesLE]
  have test (lo : 1494≤p) (hi : p≤1583) : p.Prime ↔ p∈labels := by
    let j : Fin 90 := ⟨p-1494,by omega⟩
    have eqn : 1494+j.val=p := by dsimp [j]; omega
    simpa only [eqn] using localPrime j
  constructor
  · intro hp
    obtain ⟨lo,hi⟩ := inRange _ hp
    exact ⟨⟨hi,(test lo hi).mpr hp⟩,fun h => by omega⟩
  · rintro ⟨⟨hi,pr⟩,no⟩
    exact (test (by by_contra! small; exact no ⟨by omega,pr⟩) hi).mp pr

private theorem coprime : ∀ n∈sites,Nat.gcd (a-orig n) (Nat.factorial 1493)=1 := by decide +kernel

private theorem resolve : ∀ p∈labels, ∀ j∈range 5,
    let m := p*j+a%p
    back m∈sites ∨ ∃ d∈range 1494, 2≤d ∧ m%d=a%d := by decide +kernel

theorem stock {n : ℕ} (lo : 1≤n) (hi : n≤6275) :
    n∈sites ↔ ∀ p∈(1493:ℕ).primesLE,orig n%p≠a%p := by
  constructor
  · intro h p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    intro equal
    have dvd := Nat.dvd_gcd (show p∣a-orig n from (show orig n ≡ a [MOD p] from equal).dvd')
      (Nat.dvd_factorial pr.pos le)
    rw [coprime n h] at dvd
    exact pr.not_dvd_one dvd
  · intro h
    by_cases last : n=6275
    · subst n
      decide +kernel
    have limits : 1≤orig n ∧ orig n<6276 := by unfold orig; split <;> omega
    have ret : back (orig n)=n := by
      unfold back orig
      split <;> (try split) <;> omega
    have primeHit (d : ℕ) (low : 2≤d) (eqn : orig n%d=a%d) :
        orig n%(Nat.minFac d)=a%(Nat.minFac d) :=
      (show orig n ≡ a [MOD d] from eqn).of_dvd (Nat.minFac_dvd d)
    obtain ⟨d,low,top,eqn⟩ := Plein1583_6275.At250.full_slice (orig n) limits.1 limits.2
    let p := Nat.minFac d
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have cap : p≤1583 := (Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)).trans top
    have hit : orig n%p=a%p := primeHit d low eqn
    by_cases small : p≤1493
    · exact (h p (Nat.mem_primesLE.mpr ⟨small,pr⟩) hit).elim
    have late : p∈labels := by
      rw [band]; exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨cap,pr⟩,
        fun hp => small (Nat.mem_primesLE.mp hp).1⟩
    have key : p*(orig n/p)+a%p=orig n := by rw [←hit,Nat.div_add_mod]
    have short : orig n/p∈range 5 := mem_range.mpr ((Nat.div_lt_iff_lt_mul pr.pos).mpr (by omega))
    have found := resolve p late (orig n/p) short
    dsimp only at found
    rw [key,ret] at found
    rcases found with yes|⟨v,hv,vl,ve⟩
    · exact yes
    · have pp := Nat.minFac_prime (by omega : v≠1)
      have topv := Nat.le_of_dvd (by omega : 0<v) (Nat.minFac_dvd v)
      have limit := mem_range.mp hv
      exact (h _ (Nat.mem_primesLE.mpr ⟨by omega,pp⟩) (primeHit v vl ve)).elim

private theorem separate : ∀ p∈labels, ∀ n∈sites, ∀ m∈sites,n%p=m%p → n=m := by decide +kernel

theorem deficit (b : ℕ → ℕ) : 12≤(ChargesFenetres687.missed sites labels b).card := by
  have cap (p : ℕ) (hp : p∈labels) : (ChargesFenetres687.row sites p (b p)).card≤1 := by
    apply card_le_one.mpr
    intro n hn m hm
    obtain ⟨ins,eqn⟩ := mem_filter.mp hn
    obtain ⟨ims,eqm⟩ := mem_filter.mp hm
    exact separate p hp n ins m ims (eqn.trans eqm.symm)
  have tot := ChargesFenetres687.window sites labels b
  have sum := sum_le_sum cap
  have hs : sites.card=24 := by decide +kernel
  have hp : labels.card=12 := by decide +kernel
  simp only [sum_const,nsmul_eq_mul,mul_one,hp] at sum
  omega

/-- The deficit of twelve is attained by assigning the final primes
to twelve distinct survivors. -/
theorem sharp : ∃ b : ℕ → ℕ, (ChargesFenetres687.missed sites labels b).card=12 := by
  let b : ℕ → ℕ
    | 1499 => 212 | 1511 => 644 | 1523 => 1214 | 1531 => 1772
    | 1543 => 2262 | 1549 => 2430 | 1553 => 2784 | 1559 => 2816
    | 1567 => 2870 | 1571 => 3054 | 1579 => 3092 | 1583 => 3329
    | _ => 0
  exact ⟨b,by decide +kernel⟩

end SautUnite1583
#print axioms SautUnite1583.stock
#print axioms SautUnite1583.deficit
#print axioms SautUnite1583.sharp
