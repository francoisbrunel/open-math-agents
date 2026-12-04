import QueueUniforme687

namespace EsperanceMultiplicative687
open Finset Distribution687

def multipliers (D : Finset ℕ) (H p : ℕ) :=
  (Icc 1 (H/p)).filter (fun m => ∀ q ∈ D, ¬q∣m)

def targets (D P : Finset ℕ) (H : ℕ) :=
  (Icc 1 H).filter (fun n => (∀ q ∈ D, ¬q∣n) ∧ ∃ p ∈ P, p∣n)

/-- Exact numerator of the common-prefix expectation. D and P are the
fixed zero rows at the early and late cutoffs. M supplies random rows. -/
theorem exact_mean (D M P : Finset ℕ) (H : ℕ) (posM : ∀ q ∈ M, 0<q)
    (primeD : ∀ q ∈ D, q.Prime) (primeP : ∀ p ∈ P, p.Prime)
    (dis : Disjoint D P) (sep : ∀ p ∈ P, ∀ q ∈ P, p≠q → H<p*q) :
    (∑ b : Assignment M, (misses M (targets D P H) b).card) =
      (∑ p ∈ P, (multipliers D H p).card) * ∏ q ∈ M, (q-1) := by
  classical
  rw [QueueUniforme687.mean _ _ posM]
  congr 1
  let R (p : ℕ) := (multipliers D H p).image (fun m => p*m)
  have eqn : targets D P H = P.biUnion R := by
    ext n
    constructor
    · intro hn
      obtain ⟨hl,clear,p,hp,m,rfl⟩ := mem_filter.mp hn
      obtain ⟨low,high⟩ := mem_Icc.mp hl
      refine mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨?_,(Nat.le_div_iff_mul_le (primeP p hp).pos).2 (by simpa [Nat.mul_comm] using high)⟩,?_⟩,rfl⟩⟩
      · by_contra! h; simp [show m=0 by omega] at low
      · intro q hq dv; exact clear q hq (dv.trans (dvd_mul_left _ _))
    · intro hn
      obtain ⟨p,hp,hit⟩ := mem_biUnion.mp hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hit
      obtain ⟨bounds,clear⟩ := mem_filter.mp hm
      obtain ⟨lo,hi⟩ := mem_Icc.mp bounds
      have top := (Nat.le_div_iff_mul_le (primeP p hp).pos).mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (primeP p hp).pos lo,by simpa [Nat.mul_comm] using top⟩,?_,p,hp,dvd_mul_right _ _⟩
      intro q hq dv
      rcases (primeD q hq).dvd_mul.mp dv with pq|qm
      · have same := (Nat.prime_dvd_prime_iff_eq (primeD q hq) (primeP p hp)).mp pq
        exact (Finset.disjoint_left.mp dis hq) (same ▸ hp)
      · exact clear q hq qm
  rw [eqn,card_biUnion]
  · apply sum_congr rfl
    intro p hp
    exact card_image_of_injective _ (fun m n h => Nat.eq_of_mul_eq_mul_left (primeP p hp).pos h)
  · intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro n hn kn
    have ht := mem_biUnion.mpr ⟨p,hp,hn⟩
    rw [←eqn] at ht
    obtain ⟨pos,cap⟩ := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨i,_,e⟩ := mem_image.mp hn
    obtain ⟨j,_,f⟩ := mem_image.mp kn
    have dvd := ((Nat.coprime_primes (primeP p hp) (primeP q hq)).mpr ne).mul_dvd_of_dvd_of_dvd
      (show p∣n from ⟨i,e.symm⟩) (show q∣n from ⟨j,f.symm⟩)
    exact (sep p hp q hq ne).not_ge ((Nat.le_of_dvd pos dvd).trans cap)

end EsperanceMultiplicative687
#print axioms EsperanceMultiplicative687.exact_mean
