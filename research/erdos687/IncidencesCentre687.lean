import CentreSurPrimes687

namespace IncidencesCentre687
open Finset

/-- After removing the rows through c, each collateral site has one
original owner. That prime is the only forbidden repair label in
the entire late band, including the newly introduced primes. -/
theorem owner {z x y H n c : ℕ} (a : ℕ → ℕ) (xy : x≤y) (short : H≤z*z)
    (hn : n≤H) (hc : c≤H) (ne : n≠c)
    (early : ∀ q ∈ z.primesLE, c%q≠a q%q)
    (full : ∃ p ∈ x.primesLE, n%p=a p%p)
    (lost : ∀ q ∈ x.primesLE, n%q=a q%q → c%q=a q%q) :
    ∃ p ∈ x.primesLE, z<p ∧ n%p=a p%p ∧
      (∀ q ∈ x.primesLE, n%q=a q%q → q=p) ∧
      (∀ q ∈ y.primesLE, z<q → (n%q=c%q ↔ q=p)) := by
  let Q := y.primesLE\z.primesLE
  have prime (q : ℕ) (hq : q∈Q) : z<q ∧ q.Prime := by
    obtain ⟨up,out⟩ := mem_sdiff.mp hq
    have pr := (Nat.mem_primesLE.mp up).2
    exact ⟨lt_of_not_ge (fun le => out (Nat.mem_primesLE.mpr ⟨le,pr⟩)),pr⟩
  have one := card_le_one.mp (CentreSurPrimes687.at_most_one Q prime hn hc ne short)
  obtain ⟨p,hp,hit⟩ := full
  have co := lost p hp hit
  have late {q : ℕ} (mem : q∈x.primesLE) (same : c%q=a q%q) : q∈Q := by
    obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp mem
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨cap.trans xy,pr⟩,fun he => early q he same⟩
  have pin := late hp co
  have pass : n%p=c%p := hit.trans co.symm
  have unique {q : ℕ} (mem : q∈Q) (same : n%q=c%q) : q=p :=
    one q (mem_filter.mpr ⟨mem,same⟩) p (mem_filter.mpr ⟨pin,pass⟩)
  refine ⟨p,hp,(prime p pin).1,hit,?_,?_⟩
  · intro q hq h
    exact unique (late hq (lost q hq h)) (h.trans (lost q hq h).symm)
  · intro q hq large
    have mem : q∈Q := mem_sdiff.mpr ⟨hq,fun out => large.not_ge (Nat.mem_primesLE.mp out).1⟩
    exact ⟨unique mem,fun h => h ▸ pass⟩

end IncidencesCentre687
#print axioms IncidencesCentre687.owner
