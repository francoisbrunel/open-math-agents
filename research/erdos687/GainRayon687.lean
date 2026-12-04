import InverseNatif687
import CribleFinNatif687

namespace GainRayon687
open Extension687 Progressions687

-- Native-catalogue version of the translation lemma in Extension687.
private theorem extend_given_cover_left {x z y J : ℕ} (hzx : z ≤ x) (a : ℕ → ℕ)
    (ha : ∀ n ∈ Finset.Icc 1 y, ∃ p ≤ z, p.Prime ∧ n ≡ a p [MOD p])
    (close : Completes (siftedIndices z J (fun p => a p+J-1)) (x.primesLE \ z.primesLE)) :
    Green46.IsCoveredByResidues x (y+J) := by
  classical
  by_cases h0 : J = 0
  · subst J
    refine ⟨a,?_⟩
    intro n hn
    obtain ⟨p,hp,prime,he⟩ := ha n (by simpa using hn)
    exact ⟨p,hp.trans hzx,prime,he⟩
  let b (p : ℕ) := a p + J - 1
  obtain ⟨r,hr⟩ := close
  let v (p : ℕ) := if p ≤ z then a p+J else r p+1
  refine ⟨v,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases htail : J < n
  · obtain ⟨p,hp,prime,he⟩ := ha (n-J) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    refine ⟨p,hp.trans hzx,prime,?_⟩
    simpa only [v,if_pos hp,Nat.sub_add_cancel htail.le] using he.add_right J
  · let i := n-1
    have hin : i+1 = n := by dsimp [i]; omega
    by_cases hsurv : i ∈ siftedIndices z J b
    · obtain ⟨p,hp,he⟩ := hr i hsurv
      obtain ⟨hpx,hnot⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hpx
      have hlarge : ¬p ≤ z := fun h => hnot (Nat.mem_primesLE.mpr ⟨h,prime⟩)
      exact ⟨p,le,prime,by simpa only [v,if_neg hlarge,hin] using
        (show i ≡ r p [MOD p] from he).add_right 1⟩
    · have clash : ¬∀ p ∈ z.primesLE, i%p ≠ b p%p := fun h => hsurv
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [i]; omega),h⟩)
      push Not at clash
      obtain ⟨p,hp,he⟩ := clash
      obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
      have eqn : b p+1 = a p+J := by dsimp [b]; omega
      refine ⟨p,le.trans hzx,prime,?_⟩
      simpa only [v,if_pos le,hin,eqn] using (show i ≡ b p [MOD p] from he).add_right 1

/-- Each new prime may take one survivor of the translated interval.
The finite Selberg bound permits an independently chosen sieve radius. -/
theorem gain {z x J R : ℕ} (zx : z ≤ x) (one : 1 ≤ R) (radius : R ≤ z)
    (budget : (J:ℝ)/Real.log ((R:ℝ)+1) + ((R:ℝ)*(harmonic R:ℝ))^2 ≤
      ((x.primesLE \ z.primesLE).card:ℝ)) :
    Erdos687.Y z + J ≤ Erdos687.Y x := by
  obtain ⟨a,ha⟩ := optimal_cover z
  apply Transfert687.le_Y_of_covered
  apply extend_given_cover_left zx a ha
  apply completes_of_card
  rw [CribleTransfert687.index_eq_cutoff]
  exact_mod_cast (ErreurSelberg687.cutoff_bound J z _ one radius).trans budget

/-- A radius above the old cutoff is allowed after paying for its
additional primes. The estimate hence applies even when z is small. -/
theorem gain_any_radius {z x J R : ℕ} (zx : z ≤ x) (one : 1 ≤ R) (rx : R ≤ x)
    (budget : (J:ℝ)/Real.log ((R:ℝ)+1) + ((R:ℝ)*(harmonic R:ℝ))^2 +
      (((max z R).primesLE \ z.primesLE).card:ℝ) ≤
      ((x.primesLE \ z.primesLE).card:ℝ)) :
    Erdos687.Y z + J ≤ Erdos687.Y x := by
  have mx := max_le zx rx
  have outer := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono zx)
  have old := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono (le_max_left z R))
  have new := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono mx)
  have split : (x.primesLE \ z.primesLE).card =
      (x.primesLE \ (max z R).primesLE).card + ((max z R).primesLE \ z.primesLE).card := by omega
  rw [split, Nat.cast_add] at budget
  exact (Nat.add_le_add_right (Inverse687.Y_mono (le_max_left z R)) J).trans
    (gain mx one (le_max_right z R) (by linarith))

end GainRayon687
#print axioms GainRayon687.gain
#print axioms GainRayon687.gain_any_radius
