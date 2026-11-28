import FluxIntegre687

namespace FluxTotal687
open Set MeasureTheory OAI.Erdos970 NumberTheoryLean
open NumberTheoryLean.DerivativeWeights Erdos970Dependency.InvariantDensities
open Erdos970Dependency.InvariantFiniteness

noncomputable def density (s : ℝ) := evenDensity s+oddDensity s
noncomputable def first (s : ℝ) := (Ici (2:ℝ)).indicator (fun t => (t-2)*phiEven t) s
noncomputable def second (s : ℝ) := (Ici (1:ℝ)).indicator (fun t => (t-2+1/t)*phiOdd t) s

private theorem below {f : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (zero : ∀ t < c, f t = 0) : (∫ t in a..b, f t) = 0 := by
  rw [intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := a) (b := b))] with t ht
  exact zero t (ht.2.trans_le bc)

private theorem no_even (t : ℝ) (h : t < 2) : evenDensity t = 0 := by
  simp [evenDensity,Set.indicator_of_notMem (show t ∉ Ici (2:ℝ) from not_le.mpr h)]

private theorem no_odd (t : ℝ) (h : t < 1) : oddDensity t = 0 := by
  simp [oddDensity,Set.indicator_of_notMem (show t ∉ Ici (1:ℝ) from not_le.mpr h)]

theorem window (s : ℝ) : (∫ t in s-1..s, density t) = first s+second s := by
  have e := evenDensity_integrable
  have o := oddDensity_integrable
  change (∫ t in s-1..s, evenDensity t+oddDensity t) = _
  rw [intervalIntegral.integral_add e.intervalIntegrable o.intervalIntegrable]
  by_cases hs : 1 ≤ s
  · have ez := below (by norm_num : (0:ℝ) ≤ 2) le_rfl no_even
    have oz := below (by norm_num : (0:ℝ) ≤ 1) le_rfl no_odd
    have odd := FluxIntegre687.odd hs
    rw [second,indicator_of_mem (show s ∈ Ici (1:ℝ) from hs)]
    have ap (a b : ℝ) := intervalIntegral.integral_add_adjacent_intervals
      (e.intervalIntegrable (a := (0:ℝ)) (b := a)) (e.intervalIntegrable (a := a) (b := b))
    have aq (a b : ℝ) := intervalIntegral.integral_add_adjacent_intervals
      (o.intervalIntegrable (a := (0:ℝ)) (b := a)) (o.intervalIntegrable (a := a) (b := b))
    by_cases h2 : 2 ≤ s
    · rw [first,indicator_of_mem (show s ∈ Ici (2:ℝ) from h2)]
      linarith only [FluxIntegre687.even h2,odd,ez,oz,ap 2 s,aq 1 (s-1),
        aq 1 s,ap (s-1) s,aq (s-1) s]
    · rw [first,indicator_of_notMem (show s ∉ Ici (2:ℝ) from h2),zero_add]
      have h1 : 0 ≤ s-1 := by linarith
      have e1 := below h1 (by linarith : s-1 ≤ 2) no_even
      have e2 := below (by linarith : s-1 ≤ s) (le_of_not_ge h2) no_even
      have o1 := below h1 (by linarith : s-1 ≤ 1) no_odd
      linarith only [odd,oz,e1,e2,o1,aq 1 s,aq (s-1) s]
  · rw [first,second,indicator_of_notMem (show s ∉ Ici (2:ℝ) from fun h => hs (by
        change 2 ≤ s at h; linarith)),indicator_of_notMem (show s ∉ Ici (1:ℝ) from hs)]
    rw [below (by linarith : s-1 ≤ s) (by linarith : s ≤ 2) no_even,
      below (by linarith : s-1 ≤ s) (le_of_not_ge hs) no_odd]

end FluxTotal687

#print axioms FluxTotal687.window
