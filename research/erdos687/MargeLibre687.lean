import ReferenceLibre687

/-! An explicit logarithmic saving for Erdős 687(i). The first four proofs carry through the actual reference constant chosen in openai/math (Apache-2.0), commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, in SourceRootReference, SourceRootErrorLower and SourceRootCompletion. -/

open scoped Asymptotics BigOperators

namespace OAI.Erdos970

noncomputable def coefficientLibre687 (δ : ℝ) : ℝ :=
  -δ+2*ErdosBoundaryIntegral.signedCoefficientI/Erdos970Dependency.InvariantCostBound.costMass

namespace ErdosSourceReferenceMargin
open ErdosCorrectionLimit ErdosBoundaryIntegral ErdosPositiveReference
open NumberTheoryLean.ReferenceSourceDecomposition
open Erdos970Dependency.InvariantCostBound

open Filter Set
open scoped Topology

theorem variable_reference_bound_free (δ : ℝ) (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.coefficientLibre687 δ) :
    ∃ c_L z₀ : ℝ,c_L = (Real.exp Real.eulerMascheroniConstant*u) ∧ 0 < c_L ∧ 1 < z₀ ∧ ∀ z : ℝ,z₀ ≤ z →
      c_L ≤ (ErdosInverseBoxHeight.sourceB z)^2*
        sourceReference (ErdosInverseBoxHeight.sourceW z) (sourceRootNode δ z) ∧
      c_L/(ErdosInverseBoxHeight.sourceB z)^2 ≤
        sourceReference (ErdosInverseBoxHeight.sourceW z) (sourceRootNode δ z) := by
  let c_L : ℝ := (Real.exp Real.eulerMascheroniConstant*u)
  have hc : 0 < c_L := mul_pos (Real.exp_pos _) hu
  have margin : (Real.exp Real.eulerMascheroniConstant*u) <
      Real.exp Real.eulerMascheroniConstant*(-δ+2*ErdosBoundaryIntegral.signedCoefficientI/Erdos970Dependency.InvariantCostBound.costMass) := by
    exact mul_lt_mul_of_pos_left below (Real.exp_pos _)
  have hevent := (root_sourceReference_tendsto δ).eventually (Ioi_mem_nhds margin)
  have he : ∀ᶠ z : ℝ in atTop,
      c_L ≤ (ErdosInverseBoxHeight.sourceB z)^2*
        sourceReference (ErdosInverseBoxHeight.sourceW z) (sourceRootNode δ z) ∧
      c_L/(ErdosInverseBoxHeight.sourceB z)^2 ≤
        sourceReference (ErdosInverseBoxHeight.sourceW z) (sourceRootNode δ z) := by
    filter_upwards [hevent,rootB_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with z hz hB
    have hz' : c_L < (ErdosInverseBoxHeight.sourceB z)^2*
        sourceReference (ErdosInverseBoxHeight.sourceW z) (sourceRootNode δ z) := hz
    refine ⟨hz'.le,?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
    simpa only [mul_comm] using hz'.le
  obtain ⟨z₁,hz₁⟩ := eventually_atTop.mp he
  refine ⟨c_L,max 2 z₁,rfl,hc,by have h := le_max_left (2:ℝ) z₁; linarith,?_⟩
  intro z hz
  exact hz₁ z ((le_max_right _ _).trans hz)

end ErdosSourceReferenceMargin

namespace NumberTheoryLean.SourceRootReference
open _root_.Filter FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourceDecomposition ReferenceSourcePrimeSets ReferenceProductsBasics ReferenceAdmission
open LogarithmicBinPartition SourceNodeCoordinates
open ErdosCorrectionLimit ErdosSourceReferenceMargin ErdosInverseBoxHeight
open scoped Topology

theorem variable_polynomial_margin_free (δ : ℝ) (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.coefficientLibre687 δ) : ∃ c_L : ℝ,c_L = (Real.exp Real.eulerMascheroniConstant*u) ∧ 0 < c_L ∧ ∀ᶠ top : ℝ in atTop,
    c_L ≤ (sourceB top)^2*referencePolynomial (sourceW top) (sourcePrimeSet (sourceW top) top)
      (sourceRootNode δ top).side (sourceRootNode δ top).gap := by
  obtain ⟨c_L,T,eqc,hc,_hT,hMargin⟩ := variable_reference_bound_free δ u hu below
  refine ⟨c_L,eqc,hc,?_⟩
  filter_upwards [eventually_ge_atTop T,actual_root_eventually δ,eventually_gt_atTop (1:ℝ)] with top htop hroot ht1
  have hh := (hMargin top htop).1
  rwa [source_reference_root_polynomial δ top ht1 hroot.2.1] at hh

end NumberTheoryLean.SourceRootReference
end OAI.Erdos970

namespace OAI

namespace Erdos970
open scoped _root_.Erdos970


namespace NumberTheoryLean.SourceRootErrorLower
open _root_.Filter FinitePathGeometry PrimeHistories PrimeBinMembership SourceStopPredicate
open SourceRootReference SourceCompactErrorMass StoppedErrorReduction CountErrorClassification
open StoppedCountVertex StoppedCountAdapters StoppedVertexHistory StoppedTraceSets
open LogarithmicBinScale LogarithmicBinEndpoints LogarithmicBinLabels LogarithmicBinPartition
open ErdosInverseBoxHeight ErdosCorrectionLimit ErdosSourceReferenceMargin
open ErdosPrimeInputs.PrimePrefixMass
open scoped Topology
attribute [local instance] Classical.propDecidable

theorem variable_stopped_correction_free (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.coefficientLibre687 δ) (r : ℝ) (rp : 0 < r) (ru : r < 1) (Cmin : ℝ) :
    ∃ c Clen Cs xi₀ : ℝ,c = r*((Real.exp Real.eulerMascheroniConstant*u)) ∧ 0 < c ∧ 1 ≤ Clen ∧ 0 < Cs ∧ Cmin ≤ Cs ∧ 0 < xi₀ ∧ xi₀ ≤ 1 ∧
    ∀ eta : ℝ,0 < eta → eta < 1/2 → ∀ xi : ℝ,∀ hxi : 0 < xi,xi ≤ xi₀ →
    ∃ rho : ℝ,10 < rho ∧ ∀ Kstop : ℝ,0 < Kstop →
    ∀ᶠ top : ℝ in atTop,∃ hw : 1 < sourceW top,∃ htop : sourceW top < top,
      ∀ a : ℕ → ℕ,
      let w := sourceW top
      let B := sourceB top
      let Y := sourceY top
      let small := LargePrimeDeletion.cutoffPrimes ⌊w⌋₊
      let V0 := SmallSieveFinite.smallEuler ⌊w⌋₊
      let z := sourceRootNode δ top
      let P := sourcePrimeSet w top
      let v := rootVertex z ∅ P ((Y:ℝ)*V0)
      let stop := stopCandidate Y w Cs eta Clen B xi (Kstop*(Real.log w)^2) (rho*Kstop*(Real.log w)^2)
        (lower w top xi) (width w top xi) (label (zero_lt_one.trans hw) htop hxi) a z
      c*((Y:ℝ)*V0/B^2)+
        (∑ ps∈stopped w stop P.card v,(countSurvivors Y small a (after w v ps)-referenceValue w (after w v ps))) ≤
        countSurvivors Y small a v := by
  obtain ⟨c_L,eqc,hc_L,hRef⟩ := variable_polynomial_margin_free δ u hu below
  let loss := c_L*(1-r)/4
  have heighth : 0 < loss := div_pos (mul_pos hc_L (sub_pos.mpr ru)) (by norm_num)
  obtain ⟨Cbad,K,hCbad,hK,hError⟩ := stopped_error_reduction δ 2 (loss) hδ (by norm_num) heighth
  obtain ⟨Csmall,B₀,W,hCsmall,hB₀,hW,hError⟩ := hError K (le_refl _)
  let eps := loss/Csmall
  let budget := loss/Cbad
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hbudget : 0 < budget := by dsimp [budget]; positivity
  obtain ⟨Clen,Cs,xi₀,hClen,hCs,hCsMin,hxi₀,hxi₀1,hCompact⟩ :=
    source_compact_error_mass K eps budget δ Cmin hK heps hbudget hδ hδ1
  refine ⟨(r*c_L),Clen,Cs,xi₀,by rw [eqc],by positivity,hClen,hCs,hCsMin,hxi₀,hxi₀1,?_⟩
  intro eta heta0 heta xi hxi hx
  obtain ⟨rho,hrho,hCompact⟩ := hCompact eta heta0 heta xi hxi hx
  refine ⟨rho,hrho,?_⟩
  intro Kstop hKstop
  filter_upwards [hCompact Kstop hKstop,source_root_eventually_data,actual_root_eventually δ,hRef,
    rootB_tendsto.eventually_ge_atTop B₀,rootW_tendsto.eventually_ge_atTop (max W 2)]
    with top hCompact hData hDelta hRef hB hwBound
  obtain ⟨hw,htop,hCompact⟩ := hCompact
  obtain ⟨hY,_hB3,_hw,_hwt,hcomp,_,_,_,hpower⟩ := hData
  obtain ⟨_,_,_,h199,h23,_,hcons⟩ := hDelta
  refine ⟨hw,htop,?_⟩
  intro a
  dsimp only
  let w := sourceW top
  let B := sourceB top
  let Y := sourceY top
  let small := LargePrimeDeletion.cutoffPrimes ⌊w⌋₊
  let V0 := SmallSieveFinite.smallEuler ⌊w⌋₊
  let z := sourceRootNode δ top
  let P := sourcePrimeSet w top
  let mu := (Y:ℝ)*V0
  let v := rootVertex z ∅ P mu
  let stop := stopCandidate Y w Cs eta Clen B xi (Kstop*(Real.log w)^2) (rho*Kstop*(Real.log w)^2)
    (lower w top xi) (width w top xi) (label (zero_lt_one.trans hw) htop hxi) a z
  have hw2 : 2 ≤ w := (le_max_right _ _).trans hwBound
  have hV0 : 0 < V0 := (inv_pos.mpr (zero_lt_one.trans hw)).trans_le (SmallSieveFinite.smallEuler_floor_ge_inv w hw2)
  have hmu : 0 < mu := mul_pos (by exact_mod_cast hY) hV0
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (hB₀.trans hB)
  have hRoot : z.gap=Real.log (Y:ℝ)/Real.log w-δ+2 := rfl
  have hErr := hError B w top hB ((le_max_left _ _).trans hwBound) htop hcomp Y hY z hRoot
    rfl h199 h23 hcons rfl rfl hpower a eps heps.le stop
  have hBad := hCompact z a rfl h199 h23 hcons rfl rfl hRoot
  dsimp only at hErr hBad
  have hSmallPay : Csmall*eps=loss := by dsimp [eps]; field_simp [hCsmall.ne']
  have hBadPay : Cbad*budget=loss := by dsimp [budget]; field_simp [hCbad.ne']
  have hBadScaled := mul_le_mul_of_nonneg_left hBad hCbad.le
  rw [hBadPay] at hBadScaled
  rw [hSmallPay] at hErr
  let correction := ∑ ps∈stopped w stop P.card v,(countSurvivors Y small a (after w v ps)-referenceValue w (after w v ps))
  have hScaled : (r*c_L)+(B^2/mu)*correction ≤ (B^2/mu)*countSurvivors Y small a v := by
    dsimp only [correction,mu,v,P,small,V0,z,Y,w,B,stop,loss] at *
    nlinarith
  have hf : 0 < B^2/mu := div_pos (sq_pos_of_pos hBpos) hmu
  apply (mul_le_mul_iff_right₀ hf).mp
  calc
    _ = (r*c_L)+(B^2/mu)*correction := by
      change (B^2/mu)*((r*c_L)*(mu/B^2)+correction)=_
      field_simp [hmu.ne',hBpos.ne']
    _ ≤ _ := hScaled

end NumberTheoryLean.SourceRootErrorLower


end Erdos970

end OAI


namespace OAI

namespace Erdos970
open scoped _root_.Erdos970


namespace Erdos970Final
open _root_.Filter NumberTheoryLean NumberTheoryLean.PrimeHistories
  NumberTheoryLean.SourceRootErrorLower NumberTheoryLean.StoppedCountVertex
  NumberTheoryLean.StoppedCountAdapters NumberTheoryLean.LogarithmicBinPartition
  NumberTheoryLean.LargePrimeDeletion
  ErdosInverseBoxHeight ErdosCorrectionLimit


theorem variable_root_survivor_lower_free (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.coefficientLibre687 δ) (r : ℝ) (rp : 0 < r) (ru : r < 1) : ∃ c : ℝ,c = r*((Real.exp Real.eulerMascheroniConstant*u)) ∧ 0 < c ∧ ∀ᶠ top : ℝ in atTop,
    ∀ a : ℕ → ℕ,
    c*((sourceY top : ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊/(sourceB top)^2) ≤
      countSurvivors (sourceY top) (cutoffPrimes ⌊sourceW top⌋₊) a
        (rootVertex (sourceRootNode δ top) ∅ (sourcePrimeSet (sourceW top) top)
          ((sourceY top : ℝ)*SmallSieveFinite.smallEuler ⌊sourceW top⌋₊)) := by
  obtain ⟨eta0,heta0,heta01,hCorrection⟩ := source_stopped_correction_free δ hδ hδ1
  obtain ⟨c,Clen,Cs,xi0,eqc,hc,hClen,hCs,_hCsMin,hxi0,hxi01,hError⟩ :=
    variable_stopped_correction_free δ hδ hδ1 u hu below r rp ru 1
  have hClenPos : 0 < Clen := by linarith
  obtain ⟨K,hK,hCorrection⟩ := hCorrection Cs hCs.le
  let eta : ℝ := eta0/2
  let xi : ℝ := min (xi0/2) (1/(40*Clen))
  have heta : 0 < eta := by dsimp [eta];positivity
  have hetaU : eta ≤ eta0 := by dsimp [eta];linarith
  have hetaHalf : eta < 1/2 := by dsimp [eta];linarith
  have hxi : 0 < xi := lt_min (by positivity) (by positivity)
  have hxiU : xi ≤ xi0 := (min_le_left _ _).trans (by linarith)
  have hxi1 : xi ≤ 1 := hxiU.trans hxi01
  obtain ⟨rho,hrho,hError⟩ := hError eta heta hetaHalf xi hxi hxiU
  have hKstop : 0 < 2*K := by positivity
  have hCorrection := hCorrection Clen hClenPos.le eta heta.le hetaU xi hxi hxi1 rho (by linarith)
  refine ⟨c,eqc,hc,?_⟩
  filter_upwards [hError (2*K) hKstop,hCorrection] with top hError hCorrection
  obtain ⟨_hw,_htop,hError⟩ := hError
  obtain ⟨_hwC,_htopC,hCorrection⟩ := hCorrection
  intro a
  have hLower := hError a
  have hSign := hCorrection a
  dsimp only at hLower hSign
  linarith

end Erdos970Final


end Erdos970

end OAI


namespace SourcePubliee687


open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open ErdosInverseBoxHeight

theorem variable_cutoff_free (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.coefficientLibre687 δ) (r : ℝ) (rp : 0 < r) (ru : r < 1) :
    ∀ᶠ z : ℝ in atTop, ∀ b : ℕ → ℕ,
      (r*((Real.exp Real.eulerMascheroniConstant*u)))*
        ((StockSource687.height z:ℝ)*OMA_M3.Qm ⌊StockSource687.width z⌋₊/(StockSource687.scale z)^2)
        ≤ ((LargePrimeDeletion.cutoffSurvivors (StockSource687.height z) ⌊z⌋₊ b).card:ℝ) := by
  obtain ⟨c,eqc,hc,stock⟩ := Erdos970Final.variable_root_survivor_lower_free δ hδ hδ1 u hu below r rp ru
  filter_upwards [stock,Real.tendsto_log_atTop.eventually
    JacobsthalSourceScale.sourceW_bounds_eventually,eventually_gt_atTop (1:ℝ)] with z root width pos
  have hw : sourceW z ≤ Real.log z := width.2.2
  have cut : sourceW z ≤ z := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans pos)]
  intro b
  have h := RootCutoffSurvivors.cutoff_lower_of_root_lower (sourceY z) cut
    (ErdosCorrectionLimit.sourceRootNode δ z) root b
  rw [eqc] at h
  simpa only [StockSource687.height,StockSource687.width,StockSource687.scale,OMA_M3.Qm,
    sourceY,sourceB,sourceW,SmallSieveFinite.smallEuler,LargePrimeDeletion.cutoffPrimes,one_div] using h

end SourcePubliee687

#print axioms SourcePubliee687.variable_cutoff_free
