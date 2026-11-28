import StockAsymptotique687
import BorneCoefficientExact687

namespace ExposantLimite687
open Filter OAI.Erdos970 Erdos970Dependency.InvariantCostBound
open scoped Topology Asymptotics

/-- Every saving strictly below the fixed reference coefficient transfers
to the catalogue function. No uniformity in the saving is asserted. -/
theorem upper_of_lt {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (below : s < rootCoefficient687) :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+s)) := by
  obtain ⟨b,sb,br⟩ := exists_between below
  have bp := hs.trans sb
  let gap := fun e : ℝ => (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e))
  have continuous : ContinuousAt gap 0 := by
    dsimp [gap]
    fun_prop (disch := norm_num)
  have gpos : 0 < gap 0 := by dsimp [gap]; linarith
  have eventual : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1 ∧ 0 < gap e :=
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (continuous.tendsto.eventually (Ioi_mem_nhds gpos))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ep, eu, good⟩ := (right.and eventual).exists
  change 0 < e at ep
  change 0 < (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e)) at good
  have er : 0 < 1-e := by linarith
  have ht := TransfertLimite687.transfer_with (κ := 1+e) (d := s/2)
    (by linarith) (show 0 < (2+e)*(1+e)/(1-e) by positivity)
    (by linarith) (by linarith) (sub_pos.mp good)
    (StockAsymptotique687.stock bp er (by linarith)
      (BorneCoefficient687.source_of_lt bp br) (by linarith) (by linarith))
    (ProgressionParametree687.uniform_progression_with (θ := e) (η := e)
      ep eu ep (by linarith) (by linarith))
  simpa only [show 2+2*(s/2)=2+s by ring] using ht

theorem upper : (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
    (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2+128/1000:ℝ)) := by
  apply upper_of_lt (by norm_num) (by norm_num)
  have ratio : (138:ℝ)/1000 < 2*ErdosBoundaryIntegral.signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith only [BorneCoefficientExact687.integral,BorneCout687.cost_bound]
  unfold rootCoefficient687
  linarith

end ExposantLimite687

#print axioms ExposantLimite687.upper_of_lt
#print axioms ExposantLimite687.upper
