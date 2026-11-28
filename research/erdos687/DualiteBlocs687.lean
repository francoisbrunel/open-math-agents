import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! Coordinatewise degree requirements for a compact convex family of
fractional choices can be tested against nonnegative vertex weights. -/
namespace DualiteBlocs687
open Set Finset

theorem feasible {ι : Type*} [Fintype ι] (degrees : Set (ι → ℝ))
    (conv : Convex ℝ degrees) (compact : IsCompact degrees) (target : ι → ℝ) :
    (∃ d ∈ degrees, target ≤ d) ↔
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ∃ d ∈ degrees, (∑ i, w i * target i) ≤ ∑ i, w i * d i := by
  classical
  constructor
  · rintro ⟨d,hd,h⟩ w hw
    exact ⟨d,hd,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)⟩
  · intro test
    by_contra miss
    have dis : Disjoint degrees (Ici target) := by
      exact Set.disjoint_left.mpr fun d hd ht => miss ⟨d,hd,ht⟩
    obtain ⟨f,u,v,small,uv,large⟩ := geometric_hahn_banach_compact_closed
      conv compact (convex_Ici target) isClosed_Ici dis
    let e (i : ι) := (Pi.single i (1:ℝ) : ι → ℝ)
    let w (i : ι) := f (e i)
    have lt0 := large target (le_rfl : target ≤ target)
    have nonneg (i : ι) : 0 ≤ w i := by
      by_contra! bad
      let t := (f target-v)/(-w i)
      have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr lt0.le) (by linarith)
      have mem : target+t • e i ∈ Ici target := by
        intro j
        change target j ≤ target j + t * e i j
        by_cases h : i=j <;> simp [e,Pi.single_apply,h,tp]
      have cmp := large _ mem
      rw [map_add,map_smul,smul_eq_mul] at cmp
      have eqn : t*(-w i) = f target-v := div_mul_cancel₀ _ (by linarith)
      change v < f target + t*w i at cmp
      linarith
    have dual (d : ι → ℝ) : f d = ∑ i, w i*d i := by
      have rep : d = ∑ i, d i • e i := by
        funext j
        simp [Finset.sum_apply,e,Pi.single_apply]
      conv_lhs => rw [rep]
      simp [w,map_sum,smul_eq_mul,mul_comm]
    obtain ⟨d,hd,ineq⟩ := test w nonneg
    rw [← dual, ← dual] at ineq
    exact (not_lt_of_ge ineq) ((small d hd).trans (uv.trans lt0))

/-- The second moment of rooted incidences is an average over pairs
of colors. No pointwise conjecture on the prime vertices enters this identity. -/
theorem pair_sum {P V : Type*} (colors : Finset P) (vertices : Finset V)
    (inc : P → V → ℝ) :
    ∑ v ∈ vertices, (∑ p ∈ colors, inc p v)^2 =
      ∑ p ∈ colors, ∑ q ∈ colors, ∑ v ∈ vertices, inc p v * inc q v := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem deficient {V : Type*} (vertices : Finset V) (d : V → ℝ) {avg : ℝ}
    (pos : 0 ≤ avg) (mean : ∑ v ∈ vertices, d v = vertices.card * avg) :
    ((vertices.filter (fun v => d v ≤ avg/2)).card : ℝ) * (avg/2)^2 ≤
      (∑ v ∈ vertices, (d v)^2) - vertices.card * avg^2 := by
  classical
  let bad := vertices.filter (fun v => d v ≤ avg/2)
  have less : (bad.card : ℝ) * (avg/2)^2 ≤ ∑ v ∈ vertices, (d v-avg)^2 := by
    calc
      _ = ∑ _v ∈ bad, (avg/2)^2 := by simp
      _ ≤ ∑ v ∈ bad, (d v-avg)^2 := by
        apply sum_le_sum
        intro v hv
        have small := (mem_filter.mp hv).2
        change d v ≤ avg/2 at small
        nlinarith [mul_nonneg (show 0 ≤ avg/2-d v by linarith) (show 0 ≤ 3*avg/2-d v by linarith)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => sq_nonneg _)
  have eqn : (∑ v ∈ vertices, (d v-avg)^2) =
      (∑ v ∈ vertices, (d v)^2) - vertices.card*avg^2 := by
    simp_rw [sub_sq]
    simp only [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      mean,sum_const,nsmul_eq_mul]
    ring
  exact less.trans_eq eqn

end DualiteBlocs687
#print axioms DualiteBlocs687.feasible
#print axioms DualiteBlocs687.pair_sum
#print axioms DualiteBlocs687.deficient
