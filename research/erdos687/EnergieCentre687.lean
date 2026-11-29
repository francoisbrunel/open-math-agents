import QueuePremiers687

namespace EnergieCentre687
open Finset

def hits (S : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  (S.filter fun n => n%p=a p%p).card

theorem row {S : Finset ℕ} {b H p : ℕ} (a : ℕ → ℕ)
    (window : S ⊆ Ico b (b+H)) : hits S a p ≤ H/p+1 := by
  have inj : hits S a p ≤ (range (H/p+1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n-b)/p)
    · intro n hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp (window (mem_filter.mp hn).1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro i hi j hj eqn
      change (i-b)/p = (j-b)/p at eqn
      obtain ⟨si,ri⟩ := mem_filter.mp hi
      obtain ⟨sj,rj⟩ := mem_filter.mp hj
      have li := (mem_Ico.mp (window si)).1
      have lj := (mem_Ico.mp (window sj)).1
      have same : i ≡ j [MOD p] := ri.trans rj.symm
      have rem : (i-b)%p = (j-b)%p := by
        apply Nat.ModEq.add_left_cancel' b
        simpa only [Nat.add_sub_of_le li,Nat.add_sub_of_le lj] using same
      have e : i-b = j-b := by
        calc
          _ = p*((i-b)/p)+(i-b)%p := (Nat.div_add_mod _ _).symm
          _ = p*((j-b)/p)+(j-b)%p := by rw [eqn,rem]
          _ = _ := Nat.div_add_mod _ _
      omega
  simpa using inj

/-- The two factors in the center charge need only the elementary
occupancy of one residue in each interval and a Chebyshev tail. -/
theorem energy {S U P : Finset ℕ} {b d T H z : ℕ} (a : ℕ → ℕ)
    (sw : S ⊆ Ico b (b+T)) (uw : U ⊆ Ico d (d+H)) (hz : 2 ≤ z)
    (prime : ∀ p ∈ P, z < p ∧ p.Prime) :
    (∑ p ∈ P, (hits S a p:ℝ)*hits U a p) ≤
      P.card*(1+((T:ℝ)+H)/z) + ((T:ℝ)*H)*(32/((z:ℝ)*Real.log z)) := by
  have occupancy {V : Finset ℕ} {v J p : ℕ} (w : V ⊆ Ico v (v+J)) (hp : 0<p) :
      (hits V a p:ℝ) ≤ 1+(J:ℝ)/p := by
    have h : (hits V a p:ℝ) ≤ (↑(J/p):ℝ)+1 := by exact_mod_cast row (p := p) a w
    linarith [Nat.cast_div_le (α := ℝ) (m := J) (n := p)]
  calc
    _ ≤ ∑ p ∈ P, (1+((T:ℝ)+H)/z + ((T:ℝ)*H)*(1/(p:ℝ)^2)) := by
      apply sum_le_sum
      intro p hp
      have pos := (prime p hp).2.pos
      have zp : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
      have pp : (0:ℝ) < p := by exact_mod_cast pos
      have le : (z:ℝ) ≤ p := by exact_mod_cast (prime p hp).1.le
      have mixed : ((T:ℝ)+H)/p ≤ ((T:ℝ)+H)/z := by gcongr
      calc
        _ ≤ (1+(T:ℝ)/p)*(1+(H:ℝ)/p) :=
          mul_le_mul (occupancy sw pos) (occupancy uw pos) (by positivity) (by positivity)
        _ = 1+((T:ℝ)+H)/p + ((T:ℝ)*H)*(1/(p:ℝ)^2) := by ring
        _ ≤ _ := by linarith
    _ = P.card*(1+((T:ℝ)+H)/z) + ((T:ℝ)*H)*(∑ p ∈ P, 1/(p:ℝ)^2) := by
      rw [sum_add_distrib, mul_sum]
      simp
      ring
    _ ≤ _ := by
      have tail := QueuePremiers687.reciprocal_squares P hz prime
      gcongr

end EnergieCentre687
#print axioms EnergieCentre687.row
#print axioms EnergieCentre687.energy
