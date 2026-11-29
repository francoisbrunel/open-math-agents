import InverseNatif687

namespace TemoinUniverselTerminal687
open Finset

/-- Under a complete cover, any set of survivors on which every unused
prime projection is injective requires a separate prime for each site. -/
theorem capacity {z x H : ℕ} (a : ℕ → ℕ)
    (full : ∀ n∈Icc 1 H, ∃ p≤x, p.Prime ∧ n ≡ a p [MOD p])
    (T : Finset ℕ) (survive : T⊆Transfert687.survivors z H a)
    (inj : ∀ p∈x.primesLE\z.primesLE, Set.InjOn (fun n : ℕ => n%p) T) :
    T.card≤(x.primesLE\z.primesLE).card := by
  classical
  have each (n : T) : ∃ p∈x.primesLE\z.primesLE, n.val%p=a p%p := by
    obtain ⟨inI,skip⟩ := mem_filter.mp (survive n.property)
    obtain ⟨p,le,pr,hit⟩ := full n inI
    exact ⟨p,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,fun hp => skip p hp hit⟩,hit⟩
  choose q allowed hit using each
  let f (n : ℕ) := if h : n∈T then q ⟨n,h⟩ else 0
  have inside (n) (h : n∈T) : f n∈x.primesLE\z.primesLE := by simpa [f,h] using allowed ⟨n,h⟩
  have eqn (n) (h : n∈T) : n%(f n)=a (f n)%(f n) := by simpa [f,h] using hit ⟨n,h⟩
  apply card_le_card_of_injOn f inside
  intro u hu v hv same
  have left := eqn u hu
  rw [same] at left
  exact inj _ (inside v hv) hu hv (left.trans (eqn v hv).symm)

/-- A bound on the official catalogue function follows when the sparse
witness exists for every early assignment at the same trial height. -/
theorem upper {z x H : ℕ}
    (obstruct : ∀ a : ℕ → ℕ, ∃ T : Finset ℕ, T⊆Transfert687.survivors z H a ∧
      (x.primesLE\z.primesLE).card<T.card ∧
      ∀ p∈x.primesLE\z.primesLE, Set.InjOn (fun n : ℕ => n%p) T) :
    Erdos687.Y x<H := by
  by_contra! long
  obtain ⟨a,ha⟩ := Extension687.optimal_cover x
  obtain ⟨T,sub,big,inj⟩ := obstruct a
  apply (not_le_of_gt big)
  apply capacity a _ T sub inj
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  exact ha n (mem_Icc.mpr ⟨lo,hi.trans long⟩)

end TemoinUniverselTerminal687
#print axioms TemoinUniverselTerminal687.upper
