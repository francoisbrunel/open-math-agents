import GreffeCentre687
import RayonUnite687
import EnergieCentre687

namespace CentreSurPrimes687
open Finset

def survivors (z H : ℕ) (a : ℕ → ℕ) :=
  (Icc 1 H).filter fun n => ∀ p ∈ z.primesLE, n%p≠a p%p

theorem at_most_one {n c H x : ℕ} (Q : Finset ℕ)
    (pr : ∀ p ∈ Q, x < p ∧ p.Prime) (hn : n ≤ H) (hc : c ≤ H)
    (ne : n≠c) (short : H ≤ x*x) :
    (Q.filter fun p => n%p=c%p).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pm,pa⟩ := mem_filter.mp hp
  obtain ⟨qm,qa⟩ := mem_filter.mp hq
  obtain ⟨px,pp⟩ := pr _ pm
  obtain ⟨qx,qp⟩ := pr _ qm
  by_contra neq
  have big : H<p*q := short.trans_lt (Nat.mul_lt_mul_of_le_of_lt px.le qx pp.pos)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pp qp).mpr neq)).mp
    (show n ≡ c [MOD p] ∧ n ≡ c [MOD q] from ⟨pa,qa⟩)
  exact ne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hn.trans_lt big),
    Nat.mod_eq_of_lt (hc.trans_lt big)] using e)

/-- A normalized center at the larger cutoff. Inputs are the actual
prime band, an early-survivor population, and the charged exposure. -/
theorem plant {x z y H r e : ℕ} {S : Finset ℕ} (a : ℕ → ℕ)
    (zx : z≤x) (xy : x≤y) (short : H≤x*x)
    (cover : ∀ n ∈ Icc 1 H, ∃ p ∈ x.primesLE, n%p=a p%p)
    (stock : S ⊆ survivors z H a) (geo : ∀ c ∈ S, r<c ∧ c+r≤H)
    (room : e+1 ≤ (y.primesLE\x.primesLE).card)
    (budget : (∑ p ∈ x.primesLE\z.primesLE,
      EnergieCentre687.hits S a p * EnergieCentre687.hits (survivors z H a) a p)
        < S.card*(e+1)) : RayonUnite687.good y r := by
  classical
  let E := z.primesLE
  let P := x.primesLE\E
  let Q := y.primesLE\x.primesLE
  let U := survivors z H a
  have incl {s t : ℕ} (st : s≤t) : s.primesLE ⊆ t.primesLE := by
    intro p hp
    obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨cap.trans st,pr⟩
  have ex : E ∪ P = x.primesLE := by dsimp [P,E]; exact union_sdiff_of_subset (incl zx)
  have ey : E ∪ P ∪ Q = y.primesLE := by rw [ex]; exact union_sdiff_of_subset (incl xy)
  have domain : U ⊆ Icc 1 H := filter_subset _ _
  have pr (p : ℕ) (hp : p ∈ Q) : x<p ∧ p.Prime := by
    obtain ⟨pin,out⟩ := mem_sdiff.mp hp
    have prime := (Nat.mem_primesLE.mp pin).2
    exact ⟨lt_of_not_ge (fun le => out (Nat.mem_primesLE.mpr ⟨le,prime⟩)),prime⟩
  have eqn {V : Finset ℕ} (inI : V ⊆ Icc 1 H) (p : ℕ) :
      V ∩ ((Icc 1 H).filter fun n => n%p=a p%p) = V.filter fun n => n%p=a p%p := by
    ext n
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inI h.1,h.2⟩⟩
  obtain ⟨c,hc,b,only⟩ := GreffeCentre687.repair (Icc 1 H) U S E P Q a e stock domain
    (fun _ hn => ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hn,h⟩⟩)
    (fun n hn => by
      obtain ⟨p,hp,hit⟩ := cover n (domain hn)
      exact ⟨p,mem_sdiff.mpr ⟨hp,fun he => (mem_filter.mp hn).2 p he hit⟩,hit⟩)
    (by rw [ex]; exact disjoint_sdiff)
    (fun c _ p hp => by
      rw [ey] at hp
      exact ⟨c+1,fun same => (Nat.mem_primesLE.mp hp).2.not_dvd_one
        (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' c
          (show c+1 ≡ c+0 [MOD p] from same.symm)))⟩)
    (fun c hc n hn ne => by
      have one := ReparationProtegee687.exclusions Q {c} n (by
        intro d hd
        obtain rfl := mem_singleton.mp hd
        exact at_most_one Q pr (mem_Icc.mp (domain hn)).2 (mem_Icc.mp (domain (stock hc))).2 ne short)
      have split := card_sdiff_add_card_eq_card
        (show ReparationProtegee687.allowed Q {c} n ⊆ Q from filter_subset _ _)
      simp only [card_singleton] at one
      change e+1 ≤ Q.card at room
      omega)
    (by simpa only [eqn (stock.trans domain),eqn domain,EnergieCentre687.hits] using budget)
  rw [ey] at only
  exact RayonUnite687.from_single (geo c hc).1 (geo c hc).2 b only

end CentreSurPrimes687
#print axioms CentreSurPrimes687.at_most_one
#print axioms CentreSurPrimes687.plant
