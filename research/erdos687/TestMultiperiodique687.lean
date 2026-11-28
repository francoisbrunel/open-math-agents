import FibreBlocExacte687
import Mathlib.Data.ZMod.Basic

namespace TestMultiperiodique687
open Finset FibreBlocExacte687

/-- Include the degenerate zero multiplier. The total excess capacity
of every residue of the period is the full rectangle of signed short
displacements, including those with zero column change. -/
theorem cycle {p : ℕ} [Fact p.Prime] (K W m : ℕ) (kp : K ≤ p) (wpos : 0<W)
    (unit : (m : ZMod p) ≠ 0) :
    (∑ h : ZMod p, (steps K W ((m : ℤ)*h.val) p).card) = (K-1)*(2*W-1) := by
  classical
  let A := Ico (1:ℤ) (K:ℤ) ×ˢ Ioo (-(W:ℤ)) (W:ℤ)
  let f (s : ℤ × ℤ) : ZMod p := -(s.2 : ZMod p)/((m : ZMod p)*(s.1 : ZMod p))
  have fibers (h : ZMod p) : steps K W ((m:ℤ)*h.val) p = A.filter (fun s => h=f s) := by
    ext s
    simp only [steps,A,mem_filter,mem_product,mem_Ico,mem_Ioo,and_congr_right_iff]
    intro bounds
    have su : (s.1 : ZMod p) ≠ 0 := by
      intro eqn
      have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eqn
      have pos : 0<s.1 := by omega
      have := Int.le_of_dvd pos dvd
      omega
    have den := mul_ne_zero unit su
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,f,eq_div_iff den]
    constructor <;> intro e <;> linear_combination e
  simp_rw [fibers,card_filter]
  rw [sum_comm]
  have num : A.card = (K-1)*(2*W-1) := by
    simp only [A,card_product,Int.card_Ico,Int.card_Ioo]
    congr 1 <;> omega
  simpa using num

/-- Over X consecutive multipliers, a single prime residue is sampled
at most ceil(X/p) times. The displayed integer expression equals this
ceiling when X is positive. -/
theorem repeats {p X : ℕ} (start r : ℕ) (pos : 0<p) :
    ((range X).filter fun i => (start+i)%p=r).card ≤ (X-1)/p+1 := by
  let A := (range X).filter fun i => (start+i)%p=r
  have inside : ∀ i ∈ A, i/p ∈ range ((X-1)/p+1) := by
    intro i hi
    have lim := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show i ≤ X-1 by omega)))
  have inj : Set.InjOn (fun i => i/p) (↑A : Set ℕ) := by
    intro i hi j hj eqn
    have same : start+i ≡ start+j [MOD p] := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have rem : i%p=j%p := same.add_left_cancel' start
    change i/p=j/p at eqn
    have a := Nat.mod_add_div i p
    have b := Nat.mod_add_div j p
    rw [eqn,rem] at a
    omega
  simpa using card_le_card_of_injOn (fun i => i/p) inside inj

/-- For each period, a different most crowded window can be selected.
If every such window is covered, sum its excess over the prime count.
This uses only the per-prime total budgets across the multipliers. -/
theorem aggregate {ι δ : Type*} (P : Finset ι) (T : Finset δ) (stock : δ → ℕ)
    (e : ι → δ → ℕ) (budget : ι → ℕ)
    (covered : ∀ h ∈ T, stock h ≤ ∑ p ∈ P, (1+e p h))
    (charge : ∀ p ∈ P, (∑ h ∈ T, e p h) ≤ budget p) :
    (∑ h ∈ T, (stock h-P.card)) ≤ ∑ p ∈ P, budget p := by
  calc
    _ ≤ ∑ h ∈ T, ∑ p ∈ P, e p h := by
      apply sum_le_sum
      intro h hh
      have a := covered h hh
      simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at a
      omega
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum charge

end TestMultiperiodique687
#print axioms TestMultiperiodique687.cycle
#print axioms TestMultiperiodique687.repeats
#print axioms TestMultiperiodique687.aggregate
