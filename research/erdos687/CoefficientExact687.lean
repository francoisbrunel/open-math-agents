import SommeParite687

namespace CoefficientExact687
open Set MeasureTheory OAI.Erdos970 ErdosBoundaryIntegral ErdosOmissionTail
open ErdosContinuousOmission ErdosOmissionBindings ErdosBoundaryLoss MasseParite687

theorem tail : HasSum (fun n : ℕ => omissionLossTerm (n+2)) ((49:ℝ)/72) := by
  let correction (k : ℕ) := if k%2=1 then unitMass k 2 else 0
  have even : HasSum (fun j : ℕ => correction (2*j)) 0 := by
    simpa [correction] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)
  have odd : HasSum (fun j : ℕ => correction (2*j+1)) (2*(∫ t : ℝ in 1..2, PariteResolvante687.A t)) := by
    simpa [correction, Nat.add_mod] using SommeParite687.odd_ranks
  have full := SommeResolvante687.series_eq (le_refl (0:ℝ)) (by norm_num : (1:ℝ) ≤ 2) (le_refl 2)
  have combined := full.sub (even.even_add_odd odd)
  simp only [zero_add, PariteResolvante687.corrected] at combined
  simpa only [loss_exact, correction, Pi.sub_apply] using combined

theorem coefficient : signedCoefficientI = 47/24-3*Real.log 2+(Real.log 2)^2 := by
  have s := actual_loss_summable.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    actual_first_loss_eq_one,actual_second_loss_value] at s
  linarith only [s, tail.tsum_eq, actual_signed_loss_series]

end CoefficientExact687
#print axioms CoefficientExact687.coefficient
