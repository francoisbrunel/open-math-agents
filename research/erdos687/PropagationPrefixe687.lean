import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PropagationPrefixe687
open Finset

/-- Every survivor lost by changing the prefix lies on a changed row
of the second assignment. Intersect both survivor sets with the probe
row before applying this lemma. Reverse the roles for the other sign. -/
theorem prefix_loss (S T P : Finset ℕ) (old new : ℕ → ℕ)
    (avoids : ∀ n ∈ S, ∀ r ∈ P, n % r ≠ old r)
    (lost : ∀ n ∈ S, n ∉ T → ∃ r ∈ P, n % r = new r) :
    (S \ T).card ≤ ∑ r ∈ P.filter (fun r => old r ≠ new r),
      (S.filter fun n => n % r = new r).card := by
  classical
  apply (card_le_card (t := (P.filter (fun r => old r ≠ new r)).biUnion
    (fun r => S.filter fun n => n % r = new r)) ?_).trans card_biUnion_le
  intro n hn
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hn
  obtain ⟨r,hr,hit⟩ := lost n hs ht
  exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,fun eqn => avoids n hs r hr (hit.trans eqn.symm)⟩,
    mem_filter.mpr ⟨hs,hit⟩⟩

/-- Loss of at most e at each of two residue scores still permits correct
decoding whenever the true score beats every wrong score by more than 2e. -/
theorem score_loss {good bad measuredGood measuredBad cap slack gap e : ℝ}
    (nearGood : good - e ≤ measuredGood) (nearBad : measuredBad ≤ bad + e)
    (choice : measuredGood ≤ measuredBad) (wrong : bad ≤ cap-gap)
    (room : slack ≤ gap-2*e) : slack ≤ cap-good := by linarith

/-- Convert total missed capacity into harmonic mass of decoding mistakes. -/
theorem error_mass {ι : Type*} (P B : Finset ι) (w loss : ι → ℝ)
    (gap : ℝ) (sub : B ⊆ P) (pos : ∀ p ∈ P, 0 ≤ loss p)
    (mistake : ∀ p ∈ B, gap*w p ≤ loss p) :
    gap*(∑ p ∈ B, w p) ≤ ∑ p ∈ P, loss p := by
  rw [mul_sum]
  exact (sum_le_sum mistake).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => pos p hp))

theorem advance {a : ℝ} (low : 3/4 ≤ a) (high : a < 1) :
    let b := a+(1-a)/40
    a < b ∧ b < 1 ∧ 117*(2-b-a) ≤ 316*a*(1-b) := by
  dsimp
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high.le)]

theorem strict_ratio : (316:ℚ)/117 < 1+1+1/2+1/6+1/24+1/120 := by norm_num

end PropagationPrefixe687
#print axioms PropagationPrefixe687.prefix_loss
#print axioms PropagationPrefixe687.score_loss
#print axioms PropagationPrefixe687.error_mass
#print axioms PropagationPrefixe687.advance
#print axioms PropagationPrefixe687.strict_ratio
