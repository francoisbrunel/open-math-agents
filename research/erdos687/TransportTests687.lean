import InverseNatif687

namespace TransportTests687
open Finset Extension687

/-- Moving the test sites may split residue classes. If it introduces
no new congruent pairs, any cover of the moved sites lifts back. -/
theorem lift {T P : Finset ℕ} (e : ℕ → ℕ)
    (reflects : ∀ p ∈ P, ∀ n ∈ T, ∀ m ∈ T, e n%p=e m%p → n%p=m%p)
    (h : Completes (T.image e) P) : Completes T P := by
  classical
  obtain ⟨a,cover⟩ := h
  let hit (p n : ℕ) := n∈T ∧ e n%p=a p%p
  let b (p : ℕ) := if h : ∃ n, hit p n then Classical.choose h else 0
  refine ⟨b,fun n hn => ?_⟩
  obtain ⟨p,hp,eqn⟩ := cover _ (mem_image.mpr ⟨n,hn,rfl⟩)
  have ex : ∃ m,hit p m := ⟨n,hn,eqn⟩
  obtain ⟨hm,em⟩ := Classical.choose_spec ex
  exact ⟨p,hp,by simpa only [b,dif_pos ex] using reflects p hp n hn _ hm (eqn.trans em.symm)⟩

theorem upper {T : Finset ℕ} {x H : ℕ} (e : ℕ → ℕ)
    (inside : ∀ n ∈ T, e n ∈ Icc 1 H)
    (reflects : ∀ p ∈ x.primesLE, ∀ n ∈ T, ∀ m ∈ T, e n%p=e m%p → n%p=m%p)
    (obstruction : ¬Completes T x.primesLE) : Erdos687.Y x<H := by
  by_contra! fits
  obtain ⟨a,h⟩ := optimal_cover x
  apply obstruction (lift e reflects ⟨a,?_⟩)
  intro t ht
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  obtain ⟨lo,hi⟩ := mem_Icc.mp (inside n hn)
  obtain ⟨p,hp,pr,rel⟩ := h _ (mem_Icc.mpr ⟨lo,hi.trans fits⟩)
  exact ⟨p,Nat.mem_primesLE.mpr ⟨hp,pr⟩,rel⟩

end TransportTests687
#print axioms TransportTests687.lift
#print axioms TransportTests687.upper
