import QueueUniforme687

namespace SemipremiersCommuns687
open Finset Distribution687 ChargesFenetres687

/-- Every target is a product of one middle prime and one late prime.
One common prescription on all the early primes retains at least the
mean fraction of these distinct targets. Every retained target is
hit by the zero residue at its own late prime. -/
theorem joint (E M P : Finset ℕ) (F : Finset (ℕ × ℕ))
    (primeE : ∀ q ∈ E, q.Prime) (primeM : ∀ q ∈ M, q.Prime)
    (primeP : ∀ p ∈ P, p.Prime) (dis : Disjoint E P) (mid : M ⊆ E)
    (factors : ∀ v ∈ F, v.1 ∈ P ∧ v.2 ∈ M) :
    ∃ (a : ℕ → ℕ) (T : Finset ℕ),
      F.card*(∏ q ∈ M, (q-1)) ≤ T.card*(∏ q ∈ M, q) ∧
      T ⊆ F.image (fun v => v.1*v.2) ∧
      (∀ n ∈ T, (∀ q ∈ E, n%q ≠ a q%q) ∧ ∃ p ∈ P, p∣n) := by
  classical
  let S := F.image (fun v => v.1*v.2)
  have size : S.card = F.card := by
    apply card_image_iff.mpr
    intro u hu v hv eqn
    change u.1*u.2=v.1*v.2 at eqn
    have pu := primeP _ (factors u hu).1
    have dv : u.1 ∣ v.1*v.2 := eqn ▸ dvd_mul_right _ _
    have first : u.1=v.1 := by
      rcases pu.dvd_mul.mp dv with h|h
      · exact (Nat.prime_dvd_prime_iff_eq pu (primeP _ (factors v hv).1)).mp h
      · have same := (Nat.prime_dvd_prime_iff_eq pu (primeM _ (factors v hv).2)).mp h
        exact False.elim ((Finset.disjoint_left.mp dis (mid (factors v hv).2))
          (same ▸ (factors u hu).1))
    exact Prod.ext first (Nat.eq_of_mul_eq_mul_left pu.pos (by simpa only [←first] using eqn))
  have cardA : Fintype.card (Assignment M) = ∏ q ∈ M,q := by
    calc
      _ = ∏ q : ↥M, (q:ℕ) := by simp only [Assignment,Fintype.card_pi,Fintype.card_fin]
      _ = _ := Finset.prod_coe_sort M id
  let witness : Assignment M := fun q => ⟨0,(primeM q q.property).pos⟩
  obtain ⟨b,_,hmax⟩ := Finset.exists_max_image (univ : Finset (Assignment M))
    (fun b => (misses M S b).card) ⟨witness,mem_univ _⟩
  have avg := QueueUniforme687.mean S M (fun q hq => (primeM q hq).pos)
  have h := Finset.sum_le_sum hmax
  let a (q : ℕ) : ℕ := if hq : q∈M then (b ⟨q,hq⟩).val else 0
  refine ⟨a,misses M S b,?_,Finset.filter_subset _ _,?_⟩
  · rw [← size,← avg]
    simpa [cardA,nsmul_eq_mul,mul_comm] using h
  · intro n hn
    obtain ⟨hs,avoid⟩ := mem_filter.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    refine ⟨?_,v.1,(factors v hv).1,dvd_mul_right _ _⟩
    intro q hq
    by_cases inM : q∈M
    · simpa [a,inM,Nat.mod_eq_of_lt (b ⟨q,inM⟩).isLt] using avoid ⟨q,inM⟩
    · simp only [a,dif_neg inM,Nat.zero_mod]
      intro zero
      have pq := primeE q hq
      rcases pq.dvd_mul.mp (Nat.dvd_of_mod_eq_zero zero) with h|h
      · have eqn := (Nat.prime_dvd_prime_iff_eq pq (primeP _ (factors v hv).1)).mp h
        exact (Finset.disjoint_left.mp dis hq) (eqn ▸ (factors v hv).1)
      · have eqn := (Nat.prime_dvd_prime_iff_eq pq (primeM _ (factors v hv).2)).mp h
        exact inM (eqn ▸ (factors v hv).2)

end SemipremiersCommuns687
#print axioms SemipremiersCommuns687.joint
