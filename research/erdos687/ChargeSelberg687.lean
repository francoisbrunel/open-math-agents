import GainRayon687

namespace ChargeSelberg687
open OAI.Erdos970.NumberTheoryLean SelbergOptimization Transfert687 Progressions687
open scoped BigOperators

private theorem restricted_mass (P d : ℕ) (hP : 0 < P) (hd : d ∣ P) (f : ℕ → ℝ) :
    (∑ t ∈ (P/d).divisors, f (P/t)) = ∑ l ∈ P.divisors, if d ∣ l then f l else 0 := by
  rw [← sum_multiples_reverse P d hP hd (fun t => f (P/t))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hl) hP.ne']

theorem sum_weights (s : BoundingSieve) (R : ℕ)
    (density : ∀ d, d ∣ s.prodPrimes → s.nu d = (d:ℝ)⁻¹) :
    (∑ d ∈ s.prodPrimes.divisors, |optimizedWeight s R d|) ≤ ∑ l ∈ s.prodPrimes.divisors, (∑ d ∈ l.divisors, (d:ℝ))*|diagonalTarget s R l| := by
  classical
  let P := s.prodPrimes
  let f := fun l : ℕ => |diagonalTarget s R l|
  have pp : 0 < P := Nat.pos_of_ne_zero s.prodPrimes_squarefree.ne_zero
  have point (d : ℕ) (hd : d ∈ P.divisors) : |optimizedWeight s R d| ≤
      ∑ l ∈ P.divisors, if d ∣ l then (d:ℝ)*f l else 0 := by
    have dvd := Nat.dvd_of_mem_divisors hd
    have raw := lowerMobius_abs_le (fun t => diagonalTarget s R (P/t)) (P/d)
    change |inverseMultiples P (diagonalTarget s R) d| ≤ ∑ t ∈ (P/d).divisors, f (P/t) at raw
    rw [restricted_mass P d pp dvd f] at raw
    rw [optimizedWeight, abs_div,density d dvd,abs_of_nonneg (show 0 ≤ (d:ℝ)⁻¹ by positivity),div_inv_eq_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg d)).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp
  calc
    _ ≤ ∑ d ∈ P.divisors, ∑ l ∈ P.divisors, if d ∣ l then (d:ℝ)*f l else 0 := Finset.sum_le_sum point
    _ = ∑ l ∈ P.divisors, ∑ d ∈ P.divisors, if d ∣ l then (d:ℝ)*f l else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd pp.ne' (Nat.dvd_of_mem_divisors hl),← Finset.sum_mul]

noncomputable def mass (z R : ℕ) : ℝ :=
  let P := IntervalBoundingSieve.cutoffProduct z
  let s := IntervalBoundingSieve.intervalSieve 0 0 P (IntervalBoundingSieve.cutoffProduct_squarefree z)
  ∑ l ∈ P.divisors, (∑ d ∈ l.divisors, (d:ℝ))*|diagonalTarget s R l|

noncomputable def capacity (J z R : ℕ) : ℝ :=
  (J:ℝ)/cutoffNormalization z R + (mass z R)^2

theorem interval (J z R : ℕ) (one : 1 ≤ R) (a : ℕ → ℕ) :
    ((LargePrimeDeletion.cutoffSurvivors J z a).card:ℝ) ≤ capacity J z R := by
  let P := IntervalBoundingSieve.cutoffProduct z
  let s := IntervalBoundingSieve.intervalSieve 0 0 P (IntervalBoundingSieve.cutoffProduct_squarefree z)
  let muPlus := BoundingSieve.lambdaSquared (optimizedWeight s R)
  have raw := IntervalBoundingSieve.cutoffSurvivors_card_le_upperMoebius J z a muPlus
    (optimized_upperMoebius s one)
  have heq : (∑ d ∈ P.divisors, muPlus d / d) = (cutoffNormalization z R)⁻¹ := by
    exact optimized_mainSum s one
  change _ ≤ (J:ℝ)*(∑ d ∈ P.divisors, muPlus d / d) + _ at raw
  rw [heq, ← div_eq_mul_inv] at raw
  have weights := sum_weights s R (fun _ _ => rfl)
  have err := sum_abs_lambdaSquared_le P (optimizedWeight s R)
  exact raw.trans (add_le_add le_rfl (err.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) weights 2)))

/-- Test every prefix against the sum of the individual capacities of
the remaining rows. Their residues and sieve radii may all differ. -/
theorem exclude {N x z : ℕ} (R : ℕ → ℕ) (one : ∀ p ∈ x.primesLE \ z.primesLE, 1 ≤ R p)
    (stock : ∀ a : ℕ → ℕ, (∑ p ∈ x.primesLE \ z.primesLE, capacity (N/p+1) z (R p)) <
        ((survivors z N a).card:ℝ)) : Erdos687.Y x ≤ N := by
  apply OMA.R_Erdos687_erdos_687_variants_iwaniec_R2.upper_of_survivor_budget (z := z)
  intro a
  change (∑ p ∈ x.primesLE \ z.primesLE, charge (survivors z N a) a p) < (survivors z N a).card
  have h (p : ℕ) (hp : p ∈ x.primesLE \ z.primesLE) :
      (charge (survivors z N a) a p:ℝ) ≤ capacity (N/p+1) z (R p) := by
    obtain ⟨px,nz⟩ := Finset.mem_sdiff.mp hp
    have pr := (Nat.mem_primesLE.mp px).2
    have zp : z < p := by
      by_contra! hz
      exact nz (Nat.mem_primesLE.mpr ⟨hz,pr⟩)
    obtain ⟨b,hb⟩ := charge_le_index_sieve (N := N) pr zp a
    rw [CribleTransfert687.index_eq_cutoff] at hb
    exact (by exact_mod_cast hb : (charge (survivors z N a) a p:ℝ) ≤ _).trans
      (interval _ _ _ (one p hp) b)
  exact_mod_cast (Finset.sum_le_sum h).trans_lt (stock a)

end ChargeSelberg687
#print axioms ChargeSelberg687.sum_weights
#print axioms ChargeSelberg687.interval
#print axioms ChargeSelberg687.exclude
