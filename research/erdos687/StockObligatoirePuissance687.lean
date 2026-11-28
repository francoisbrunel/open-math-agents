import CapacitePuissance687

namespace StockObligatoirePuissance687
open Filter Finset Transfert687
open scoped BigOperators

theorem thin_if_covered :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ → ℕ,
    (∀ n ∈ Icc 1 (k^20), ∃ p ≤ k^12, p.Prime ∧ n%p=a p%p) →
    ((survivors (k^10) (k^20) a).card:ℝ) ≤ (47/1000)*(k:ℝ)^20/Real.log k := by
  filter_upwards [CapacitePuissance687.charge_bound] with k budget
  intro a full
  have h := OMA.R_Erdos687_erdos_687_variants_iwaniec_R2.survivor_le_sum
    (z := k^10) a full
  change (survivors (k^10) (k^20) a).card ≤
    ∑ p ∈ (k^12).primesLE \ (k^10).primesLE, charge (survivors (k^10) (k^20) a) a p at h
  have cast : ((survivors (k^10) (k^20) a).card:ℝ) ≤
    ∑ p ∈ (k^12).primesLE \ (k^10).primesLE, (charge (survivors (k^10) (k^20) a) a p:ℝ) := by
    exact_mod_cast h
  exact cast.trans (budget a)

end StockObligatoirePuissance687
#print axioms StockObligatoirePuissance687.thin_if_covered
