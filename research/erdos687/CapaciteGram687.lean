import FenetresCorrelation687

namespace CapaciteGram687
open CorrelationCentre687 FenetresCorrelation687 Finset

theorem one_class {L : ℕ} [NeZero L] (a : ZMod L) (H : ℕ) (w : ℕ → ℤ)
    (weight : ∀ n, 0≤w n ∧ w n≤1) :
    0 ≤ ∑ n ∈ range (H+1), hit a n*w n ∧
      (∑ n ∈ range (H+1), hit a n*w n) ≤ (H/L:ℕ)+1 := by
  have eqn : (∑ n ∈ range (H+1), hit a n*w n) = fiber L a.val H w := by
    unfold fiber
    apply sum_congr rfl
    intro n _
    have eqv : (n : ZMod L)=a ↔ n%L=a.val := by
      rw [← ZMod.val_natCast]
      exact (ZMod.val_injective L).eq_iff.symm
    simp [hit,eqv,ite_mul]
  rw [eqn]
  have decomp : H/L*L+H%L=H := by rw [Nat.mul_comm,Nat.div_add_mod]
  have form := residue_sum (ZMod.val_lt a) (Nat.mod_lt H (NeZero.pos L)) (H/L) w
  rw [decomp] at form
  rw [form]
  have lo : 0≤∑ j ∈ range (H/L), w (j*L+a.val) := sum_nonneg fun j _ => (weight _).1
  have hi : (∑ j ∈ range (H/L), w (j*L+a.val)) ≤ (H/L:ℕ) := by
    simpa using (sum_le_sum (s:=range (H/L)) fun j _ => (weight (j*L+a.val)).2)
  have v := weight (H/L*L+a.val)
  split_ifs <;> omega

/-- In an arbitrary subset of the interval each sign of the CRT
product occupies at most two classes. This complements the cancellation
estimate that depends on the number of earlier sieving primes. -/
theorem masked {p q : ℕ} [NeZero p] [NeZero q] (cop : p.Coprime q) (a : ZMod p)
    (b : ZMod q) (H : ℕ) (w : ℕ → ℤ) (weight : ∀ n, 0≤w n ∧ w n≤1) :
    |∑ n ∈ range (H+1), signRow a n*signRow b n*w n| ≤ 2*((H/(p*q):ℕ)+1 : ℤ) := by
  let C (u : ZMod p) (v : ZMod q) :=
    ∑ n ∈ range (H+1), hit u n*hit v n*w n
  have bound (u : ZMod p) (v : ZMod q) :
      0≤C u v ∧ C u v≤((H/(p*q):ℕ)+1 : ℤ) := by
    simpa only [C,joint cop] using one_class ((ZMod.chineseRemainder cop).symm (u,v)) H w weight
  have exp (n : ℕ) : signRow a n*signRow b n*w n =
      hit a n*hit b n*w n+hit (-a) n*hit (-b) n*w n-
      hit a n*hit (-b) n*w n-hit (-a) n*hit b n*w n := by unfold signRow; ring
  simp only [exp,sum_sub_distrib,sum_add_distrib]
  change |C a b+C (-a) (-b)-C a (-b)-C (-a) b|≤_
  rw [abs_le]
  have pp := bound a b
  have mm := bound (-a) (-b)
  have pm := bound a (-b)
  have mp := bound (-a) b
  omega

end CapaciteGram687
#print axioms CapaciteGram687.masked
