import InverseNatif687

namespace PetitesFibres687

/-- Inside the first w*p indices, a fixed class modulo p can meet
each allowed class modulo the coprime wheel w at most once. -/
theorem wheel {S R : Finset ℕ} {p w a : ℕ} (cop : w.Coprime p)
    (short : ∀ n ∈ S, n < w*p)
    (allowed : ∀ n ∈ S, n%w ∈ R)
    (row : ∀ n ∈ S, n%p = a%p) : S.card ≤ R.card := by
  classical
  have inj : Set.InjOn (fun n : ℕ => n%w) S := by
    intro u hu v hv equal
    have join := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨show u ≡ v [MOD w] from equal, show u ≡ v [MOD p] from (row u hu).trans (row v hv).symm⟩
    exact join.eq_of_lt_of_lt (short u hu) (short v hv)
  rw [← Finset.card_image_of_injOn inj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr allowed)

theorem pair_bound {S : Finset ℕ} {p a b c : ℕ} (cop : Nat.Coprime 6 p)
    (short : ∀ n ∈ S, n < 6*p)
    (early : ∀ n ∈ S, n%2 ≠ b%2 ∧ n%3 ≠ c%3)
    (row : ∀ n ∈ S, n%p = a%p) : S.card ≤ 2 := by
  let R := (Finset.range 6).filter (fun j => j%2 ≠ b%2 ∧ j%3 ≠ c%3)
  have sizes : ∀ i : Fin 2, ∀ j : Fin 3,
      ((Finset.range 6).filter (fun t => t%2 ≠ i.val ∧ t%3 ≠ j.val)).card = 2 := by decide
  have cardR : R.card = 2 := sizes ⟨b%2,by omega⟩ ⟨c%3,by omega⟩
  rw [← cardR]
  apply wheel cop short _ row
  intro n hn
  have h := early n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩

theorem singleton_bound {S : Finset ℕ} {p a b : ℕ} (cop : Nat.Coprime 2 p)
    (short : ∀ n ∈ S, n < 2*p) (early : ∀ n ∈ S, n%2 ≠ b%2)
    (row : ∀ n ∈ S, n%p = a%p) : S.card ≤ 1 := by
  have bound : S.card ≤ ({1-b%2} : Finset ℕ).card := by
    apply wheel cop short _ row
    intro n hn
    have h := early n hn
    exact Finset.mem_singleton.mpr (by omega)
  simpa using bound

end PetitesFibres687

#print axioms PetitesFibres687.wheel
#print axioms PetitesFibres687.pair_bound
#print axioms PetitesFibres687.singleton_bound
