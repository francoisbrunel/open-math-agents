import FenetresCorrelation687

namespace DensiteFenetres687
open FenetresCorrelation687 Finset

theorem average {M : ℕ} [NeZero M] (W : ZMod M → ℤ) (k : ℕ) :
    ∃ d : ZMod M, (2*(k:ℤ)+1)*(∑ t, W t) ≤ (M:ℤ)*window W d k := by
  have shift (i : ZMod M) : (∑ t : ZMod M, W (t+i)) = ∑ t, W t :=
    Fintype.sum_equiv (Equiv.addRight i) _ _ (fun _ => rfl)
  have total : (∑ d : ZMod M, window W d k) = (2*(k:ℤ)+1)*(∑ t, W t) := by
    unfold window
    rw [sum_add_distrib, sum_comm (s:=univ) (t:=range k)]
    simp only [sum_add_distrib, sub_eq_add_neg, shift, sum_const, card_range, nsmul_eq_mul]
    ring
  obtain ⟨d,_,maximum⟩ := exists_max_image univ (fun d : ZMod M => window W d k) univ_nonempty
  refine ⟨d,?_⟩
  rw [←total]
  calc
    _ ≤ ∑ _t : ZMod M, window W d k := sum_le_sum (fun t ht => maximum t ht)
    _ = _ := by simp [ZMod.card]

/-- Sieving out both 1 and -1 for every odd prime through z empties
the whole integer interval from 4 to z-1. -/
theorem gap {n : ℕ} (large : 4≤n) :
    ∃ p : ℕ, p.Prime ∧ 2<p ∧ p≤n+1 ∧ (p∣n-1 ∨ p∣n+1) := by
  have choosePrime (d : ℕ) (lo : 2≤d) (odd : d%2=1) (le : d≤n+1)
      (div : d∣n-1 ∨ d∣n+1) :
      ∃ p : ℕ, p.Prime ∧ 2<p ∧ p≤n+1 ∧ (p∣n-1 ∨ p∣n+1) := by
    have prime := Nat.minFac_prime (show d≠1 by omega)
    have dv := Nat.minFac_dvd d
    have ne : d.minFac ≠ 2 := by
      intro eqn
      rw [eqn] at dv
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    exact ⟨d.minFac,prime,by have := prime.two_le; omega,
      (Nat.minFac_le (by omega)).trans le,div.imp (dvd_trans dv) (dvd_trans dv)⟩
  by_cases even : n%2=0
  · apply choosePrime (n-1) (by omega) (by omega) (by omega) (Or.inl (dvd_refl _))
  · let d := 2*(n/4)+1
    refine choosePrime d (by dsimp [d]; omega) (by dsimp [d]; omega) (by dsimp [d]; omega) ?_
    rcases (show n%4=1 ∨ n%4=3 by omega) with lo|hi
    · exact Or.inr ⟨2,by dsimp [d]; omega⟩
    · exact Or.inl ⟨2,by dsimp [d]; omega⟩

end DensiteFenetres687
#print axioms DensiteFenetres687.average
#print axioms DensiteFenetres687.gap
