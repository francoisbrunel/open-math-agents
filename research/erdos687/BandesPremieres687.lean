import PaquetsFinaux687

namespace BandesPremieres687
open Extension687

def targets (x J : ℕ) := (Finset.Icc (x+1) (x+J)).filter Nat.Prime

/-- Once zero rows remove all composites, a packet matching on the
prime targets gives an actual cover with the whole prefix prescribed. -/
theorem anchored {x z J t : ℕ} (positive : 0 < x) (zx : z ≤ x)
    (short : x+J ≤ z^2) {Q : Finset ℕ}
    (rows : Q ⊆ x.primesLE \ z.primesLE) (G : ℕ → Finset ℕ) (b : ℕ → ℕ)
    (inside : ∀ p ∈ Q, G p ⊆ targets x J)
    (size : ∀ p ∈ Q, (G p).card = t)
    (separate : (↑Q : Set ℕ).PairwiseDisjoint G)
    (residue : ∀ p ∈ Q, ∀ n ∈ G p, n%p = b p%p)
    (budget : (targets x J).card + Q.card ≤ (x.primesLE \ z.primesLE).card + Q.card*t) :
    ∃ a : ℕ → ℕ, (∀ p ≤ z, a p = 0) ∧
      ∀ n ∈ Finset.Icc (x+1) (x+J), ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p] := by
  obtain ⟨c,hc⟩ := PaquetsFinaux687.completes_of_packets rows G b inside size separate residue budget
  refine ⟨fun p => if p ≤ z then 0 else c p, fun p hp => by simp [hp], ?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases prime : n.Prime
  · obtain ⟨p,hp,hit⟩ := hc n (Finset.mem_filter.mpr ⟨hn,prime⟩)
    obtain ⟨hx,hz⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨bound,pp⟩ := Nat.mem_primesLE.mp hx
    have large : ¬p ≤ z := fun h => hz (Nat.mem_primesLE.mpr ⟨h,pp⟩)
    exact ⟨p,bound,pp,by simpa [large,Nat.ModEq] using hit⟩
  · have square := Nat.minFac_sq_le_self (by omega : 0 < n) prime
    have small : n.minFac ≤ z := by
      by_contra! h
      have strict : z^2 < n.minFac^2 := by gcongr
      omega
    refine ⟨n.minFac,small.trans zx,Nat.minFac_prime (by omega),?_⟩
    simpa only [if_pos small] using Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd n)

theorem lower_of_interval {x J : ℕ} (a : ℕ → ℕ)
    (covered : ∀ n ∈ Finset.Icc (x+1) (x+J), ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]) :
    J ≤ Erdos687.Y x := by
  apply Transfert687.le_Y_of_covered
  let b (p : ℕ) := a p+p-(x%p)
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨p,hp,prime,hit⟩ := covered (x+n) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have lift : x ≡ x%p [MOD p] := by simp [Nat.ModEq]
  have good : x+b p ≡ a p [MOD p] := calc
    _ ≡ x%p+b p [MOD p] := lift.add_right _
    _ = a p+p := by have := Nat.mod_lt x prime.pos; dsimp [b]; omega
    _ ≡ a p [MOD p] := by simp [Nat.ModEq]
  exact ⟨p,hp,prime,(hit.trans good.symm).add_left_cancel' x⟩

end BandesPremieres687

#print axioms BandesPremieres687.anchored
#print axioms BandesPremieres687.lower_of_interval
