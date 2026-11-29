import BorneCarreMaximum687
import ChargeAmortie687

namespace MaximumAmorti687
open Finset BorneCarreMaximum687

def score (x H : ℕ) (a : ℕ → ℕ) (t : ℚ) :=
  ChargeAmortie687.stat (Icc 1 H) (multiplicity x a) t

theorem same_holes (x H : ℕ) (a : ℕ → ℕ) :
    ((Icc 1 H).filter fun n => multiplicity x a n=0)=Transfert687.survivors x H a := by
  ext n
  simp [BorneCarreMaximum687.multiplicity,Transfert687.survivors,filter_eq_empty_iff]

theorem bounds (x H : ℕ) (a : ℕ → ℕ) (t : ℚ) (pos : 0≤t) (small : t≤1/2) :
    ((Transfert687.survivors x H a).card:ℚ)-H*t^2 ≤ score x H a t ∧
      score x H a t ≤ ((Transfert687.survivors x H a).card:ℚ) := by
  have h := ChargeAmortie687.bounds (Icc 1 H) (multiplicity x a) t pos small
  rw [same_holes] at h
  simpa [score,Nat.card_Icc] using h

/-- A nonpositive damped test on a single profile can be converted
back into an actual interval cover by spending one fresh row per hole. -/
theorem repair {x y H : ℕ} (le : x≤y) (a : ℕ → ℕ) (t : ℚ)
    (pos : 0≤t) (small : t≤1/2) (fails : score x H a t ≤ 0)
    (budget : (H:ℚ)*t^2 ≤ (y.primesLE \ x.primesLE).card) :
    H ≤ Erdos687.Y y := by
  have low := (bounds x H a t pos small).1
  have enough : (Transfert687.survivors x H a).card ≤ (y.primesLE \ x.primesLE).card := by
    exact_mod_cast (show ((Transfert687.survivors x H a).card:ℚ) ≤
        ((y.primesLE \ x.primesLE).card:ℚ) by linarith)
  exact Transfert687.le_Y_of_covered (Bords687.finish_singletons le a enough)

/-- Conversely, beyond the enlarged maximum all profiles have an
explicit positive margin, measured by the size of the fresh reserve. -/
theorem margin {x y H : ℕ} (le : x≤y) (beyond : Erdos687.Y y < H)
    (a : ℕ → ℕ) (t : ℚ) (pos : 0≤t) (small : t≤1/2) :
    ((y.primesLE \ x.primesLE).card:ℚ)+1-H*t^2 ≤ score x H a t := by
  have necessary : (y.primesLE \ x.primesLE).card < (Transfert687.survivors x H a).card := by
    by_contra! h
    exact beyond.not_ge (Transfert687.le_Y_of_covered (Bords687.finish_singletons le a h))
  have lifted : ((y.primesLE \ x.primesLE).card:ℚ)+1 ≤
      ((Transfert687.survivors x H a).card:ℚ) := by exact_mod_cast necessary
  linarith only [lifted,(bounds x H a t pos small).1]

end MaximumAmorti687
#print axioms MaximumAmorti687.repair
#print axioms MaximumAmorti687.margin
