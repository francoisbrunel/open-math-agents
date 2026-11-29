import MaximumAmorti687
import SommeDiviseursAmortie687
import TransformationAmortie687
import TranslationDiviseurs687

namespace BorneSommeDiviseurs687
open Finset

def interval (x B H : ℕ) (t : ℚ) :=
  let g := TransformationAmortie687.value t (t-1) 1
  SommeDiviseursAmortie687.divisorSum x.primesLE g (B+H) -
    SommeDiviseursAmortie687.divisorSum x.primesLE g B

theorem loadTerm (t : ℚ) (j : ℕ) :
    TransformationAmortie687.value t t 1 j = ChargeAmortie687.term t j := by
  rw [TransformationAmortie687.payoff]
  simp [Finset.sum_range_succ,ChargeAmortie687.term]
  ring

theorem sites (H : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range H, f (j+1)) = ∑ n ∈ Icc 1 H, f n := by
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega,by have := mem_range.mp hj; omega⟩
  · intro i _ j _ eqn
    omega
  · intro n hn
    obtain ⟨l,h⟩ := mem_Icc.mp hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

theorem evaluation (x B H : ℕ) (a : ℕ → ℕ) (t : ℚ)
    (coord : ∀ n p, p ∈ x.primesLE → (p∣B+n ↔ n%p=a p%p)) :
    interval x B H t = MaximumAmorti687.score x H a t := by
  let g := TransformationAmortie687.value t (t-1) 1
  have prime : ∀ p ∈ x.primesLE, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have atSite (n : ℕ) : SommeDiviseursAmortie687.localSum x.primesLE g (B+n) =
      ChargeAmortie687.term t (BorneCarreMaximum687.multiplicity x a n) := by
    have rows : (x.primesLE.filter fun p => p∣B+n) =
        (x.primesLE.filter fun p => n%p=a p%p) := by
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => coord n p hp
    rw [SommeDiviseursAmortie687.binomial]
    simp only [rows]
    exact (TransformationAmortie687.transform t 1 _).symm.trans (loadTerm t _)
  unfold interval
  rw [← SommeDiviseursAmortie687.window _ prime g]
  simp_rw [Nat.add_assoc B,atSite]
  exact sites H (fun n => ChargeAmortie687.term t (BorneCarreMaximum687.multiplicity x a n))

/-- Every translation is itself a legal profile. -/
theorem translated (x B H : ℕ) (t : ℚ) :
    interval x B H t = MaximumAmorti687.score x H (fun p => p-B%p) t := by
  apply evaluation
  intro n p hp
  have hlt := Nat.mod_lt B (Nat.mem_primesLE.mp hp).2.pos
  have red : B ≡ B%p [MOD p] := by simp [Nat.ModEq]
  have zero : B+(p-B%p) ≡ 0 [MOD p] := by
    have sum : B%p+(p-B%p)=p := by omega
    simpa [Nat.ModEq,sum] using red.add_right (p-B%p)
  constructor
  · intro hit
    exact ((Nat.modEq_zero_iff_dvd.mpr hit).trans zero.symm).add_left_cancel' B
  · intro hit
    exact Nat.modEq_zero_iff_dvd.mp
      (((show n ≡ p-B%p [MOD p] from hit).add_left B).trans zero)

theorem margin {x y H : ℕ} (le : x≤y) (beyond : Erdos687.Y y < H)
    (B : ℕ) (t : ℚ) (pos : 0≤t) (small : t≤1/2) :
    ((y.primesLE \ x.primesLE).card:ℚ)+1-H*t^2 ≤ interval x B H t := by
  rw [translated]
  exact MaximumAmorti687.margin le beyond _ t pos small

/-- Positivity of the explicit floor sum for every translation in one
period excludes any legal cover of this height. -/
theorem upper (x H : ℕ) (t : ℚ) (pos : 0≤t) (small : t≤1/2)
    (estimate : ∀ B < ∏ p ∈ x.primesLE, p, 0 < interval x B H t) :
    Erdos687.Y x < H := by
  by_contra! big
  obtain ⟨a,covers⟩ := Extension687.optimal_cover x
  obtain ⟨B,bound,coord⟩ := TranslationDiviseurs687.weight_coordinates x.primesLE
    (fun p hp => (Nat.mem_primesLE.mp hp).2) a
  have good := estimate B bound
  rw [evaluation _ _ _ _ _ coord] at good
  have empty : Transfert687.survivors x H a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨inside,avoid⟩ := mem_filter.mp hn
    obtain ⟨l,h⟩ := mem_Icc.mp inside
    obtain ⟨p,px,pr,hit⟩ := covers n (mem_Icc.mpr ⟨l,h.trans big⟩)
    exact avoid p (Nat.mem_primesLE.mpr ⟨px,pr⟩) hit
  have le := (MaximumAmorti687.bounds x H a t pos small).2
  simp [empty] at le
  linarith

end BorneSommeDiviseurs687
#print axioms BorneSommeDiviseurs687.evaluation
#print axioms BorneSommeDiviseurs687.margin
#print axioms BorneSommeDiviseurs687.upper
