import ChargeSelberg687
import MoyenneSelberg687

namespace CapaciteUniforme687
open Finset ChargeSelberg687 OAI.Erdos970.NumberTheoryLean SelbergOptimization
open scoped BigOperators ArithmeticFunction.Moebius

private noncomputable abbrev sieve (z : ℕ) :=
  IntervalBoundingSieve.intervalSieve 0 0 (IntervalBoundingSieve.cutoffProduct z)
    (IntervalBoundingSieve.cutoffProduct_squarefree z)

private theorem local_mass {l z : ℕ} (sf : Squarefree l) :
    (∑ d ∈ l.divisors, (d:ℝ))*(sieve z).selbergTerms l =
      ∏ p ∈ l.primeFactors, (1+2/((p:ℝ)-1)) := by
  have sig : (∑ d ∈ l.divisors, d) = ∏ p ∈ l.primeFactors, (p+1) := by
    rw [Nat.sum_divisors sf.ne_zero]
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    simp [Finset.sum_range_succ,add_comm]
  have sigR : (∑ d ∈ l.divisors, (d:ℝ)) = ∏ p ∈ l.primeFactors, ((p:ℝ)+1) := by
    simpa only [Nat.cast_sum,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ℝ)) sig
  rw [sigR, BoundingSieve.selbergTerms_apply]
  change _ * ((l:ℝ)⁻¹*(∏ p ∈ l.primeFactors, (1-(p:ℝ)⁻¹)⁻¹)) = _
  have lp : (l:ℝ) = ∏ p ∈ l.primeFactors, (p:ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ))
      (Nat.prod_primeFactors_of_squarefree sf).symm
  rw [lp,← prod_inv_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  have den : 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p := by field_simp
  rw [den,inv_div]
  field_simp [hp0,hp1] <;> ring

theorem mass_bound {R z : ℕ} (one : 1 ≤ R) :
    mass z R ≤ 4*R/cutoffNormalization z R := by
  let s := sieve z
  let D := s.prodPrimes.divisors.filter (fun l => l ≤ R)
  let weight (l : ℕ) : ℝ := ∏ p ∈ R.primesLE.filter (fun p => p∣l), (1+2/((p:ℝ)-1))
  have gp := normalization_pos s one
  change _ ≤ 4*R/normalization s R
  apply (le_div_iff₀ gp).2
  change (∑ l ∈ s.prodPrimes.divisors, (∑ d ∈ l.divisors, (d:ℝ))*|diagonalTarget s R l|)*
    normalization s R ≤ _
  rw [sum_mul]
  have identity : (∑ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ l.divisors, (d:ℝ))*|diagonalTarget s R l| * normalization s R) =
      ∑ l ∈ D, weight l := by
    dsimp only [D]
    rw [sum_filter]
    apply sum_congr rfl
    intro l hl
    have sf := s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hl)
    by_cases small : l ≤ R
    · have hmu : |(μ l:ℝ)| = 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree sf
      rw [diagonalTarget,if_pos small,if_pos small,abs_div,abs_mul,hmu,one_mul,
        abs_of_pos (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)),abs_of_pos gp,
        ← mul_div_assoc,div_mul_cancel₀ _ gp.ne']
      have factors : R.primesLE.filter (fun p => p∣l) = l.primeFactors := by
        ext p
        simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨_,pr⟩,dv⟩
          exact ⟨pr,dv,sf.ne_zero⟩
        · rintro ⟨pr,dv,_⟩
          exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) dv).trans small,pr⟩,dv⟩
      simpa only [s,weight,factors] using (local_mass (z:=z) sf)
    · simp [diagonalTarget,small]
  rw [identity]
  have sub : D ⊆ Icc 1 R := fun l hl => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
  have wn (l : ℕ) : 0 ≤ weight l := by
    apply prod_nonneg
    intro p hp
    have : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_lt
    positivity
  apply (sum_le_sum_of_subset_of_nonneg sub (fun l _ _ => wn l)).trans
  have shift : (∑ l ∈ Icc 1 R, weight l) = ∑ j ∈ range R, weight (j+1) := by
    refine sum_bij' (fun l _ => l-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro l hl; obtain ⟨_,_⟩ := mem_Icc.mp hl; apply mem_range.mpr; omega
    · intro j hj; have := mem_range.mp hj; apply mem_Icc.mpr; omega
    · intro l hl; have := (mem_Icc.mp hl).1; omega
    · intro j _; omega
    · intro l hl; rw [Nat.sub_add_cancel (mem_Icc.mp hl).1]
  rw [shift]
  dsimp only [weight]
  exact_mod_cast MoyenneSelberg687.average R

theorem interval {J z R : ℕ} (one : 1 ≤ R) (a : ℕ → ℕ) :
    ((LargePrimeDeletion.cutoffSurvivors J z a).card:ℝ) ≤
      J/cutoffNormalization z R + (4*R/cutoffNormalization z R)^2 := by
  apply (ChargeSelberg687.interval J z R one a).trans
  apply add_le_add le_rfl
  apply pow_le_pow_left₀ _ (mass_bound one)
  exact sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (abs_nonneg _)

end CapaciteUniforme687
#print axioms CapaciteUniforme687.mass_bound
#print axioms CapaciteUniforme687.interval
