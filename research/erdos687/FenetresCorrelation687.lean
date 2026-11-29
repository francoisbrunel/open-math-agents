import CorrelationCentre687

namespace FenetresCorrelation687
open Finset

/-- Weighted sum through H inclusive on one residue. -/
def fiber (L d H : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ n ∈ range (H+1), if n%L=d then w n else 0

private theorem block {L len : ℕ} (bound : len≤L) (k d : ℕ) (w : ℕ → ℤ) :
    (∑ i ∈ range len, if (k*L+i)%L=d then w (k*L+i) else 0) =
      if d<len then w (k*L+d) else 0 := by
  calc
    _ = ∑ i ∈ range len, if i=d then w (k*L+i) else 0 := by
      apply sum_congr rfl
      intro i hi
      have lt := (mem_range.mp hi).trans_le bound
      simp [Nat.add_mod,Nat.mod_eq_of_lt lt]
    _ = _ := by simp

private theorem blocks (L d k : ℕ) (hd : d<L) (w : ℕ → ℤ) :
    (∑ n ∈ range (k*L), if n%L=d then w n else 0) =
      ∑ j ∈ range k, w (j*L+d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, block (le_refl L)]
    simp [hd]

theorem residue_sum {L d t : ℕ} (hd : d<L) (ht : t<L) (k : ℕ) (w : ℕ → ℤ) :
    fiber L d (k*L+t) w = (∑ j ∈ range k, w (j*L+d)) +
      if d≤t then w (k*L+d) else 0 := by
  unfold fiber
  rw [Nat.add_assoc, sum_range_add, blocks L d k hd, block (show t+1≤L by omega)]
  simp

def window {M : ℕ} (W : ZMod M → ℤ) (d : ZMod M) (k : ℕ) : ℤ :=
  W d + ∑ i ∈ range k, (W (d+(i+1 : ℕ)) + W (d-(i+1 : ℕ)))

def pairCount (L d H : ℕ) (w : ℕ → ℤ) : ℤ := fiber L d H w + fiber L (L-d) H w

private theorem change_one {L d r : ℕ} (pos : 0<d) (small : 2*d<L) (hr : r<L)
    (k : ℕ) (w : ℕ → ℤ) (rangeW : ∀ n, 0≤w n ∧ w n≤1) :
    let D := pairCount L d (k*L+r) w - pairCount L d (k*L+L/2) w
    (r≤L/2 → -1≤D ∧ D≤0) ∧ (L/2≤r → 0≤D ∧ D≤1) := by
  have dl : d<L := by omega
  have nl : L-d<L := by omega
  have half : L/2<L := by omega
  have a := rangeW (k*L+d)
  have b := rangeW (k*L+(L-d))
  dsimp only [pairCount]
  rw [residue_sum dl hr, residue_sum nl hr, residue_sum dl half, residue_sum nl half]
  simp only [if_pos (show d≤L/2 by omega), if_neg (show ¬L-d≤L/2 by omega), add_zero]
  split_ifs <;> constructor <;> intro hh <;> constructor <;> omega

/-- For bounded indicator weights, the correlation at an arbitrary
cutoff differs by at most one from the half-period correlation. -/
theorem remainder_error {L u v r : ℕ} (up : 0<u) (us : 2*u<L)
    (vp : 0<v) (vs : 2*v<L) (hr : r<L) (k : ℕ) (w : ℕ → ℤ) (hw : ∀ n, 0≤w n ∧ w n≤1) :
    |(pairCount L u (k*L+r) w - pairCount L v (k*L+r) w) -
      (pairCount L u (k*L+L/2) w - pairCount L v (k*L+L/2) w)| ≤ 1 := by
  have U := change_one up us hr k w hw
  have V := change_one vp vs hr k w hw
  dsimp only at U V
  rw [abs_le]
  rcases le_total r (L/2) with lo|hi
  · obtain ⟨lu,hu⟩ := U.1 lo
    obtain ⟨lv,hv⟩ := V.1 lo
    omega
  · obtain ⟨lu,hu⟩ := U.2 hi
    obtain ⟨lv,hv⟩ := V.2 hi
    omega

/-- In a short interval even an arbitrary prior sieve leaves each
opposite pair with at most one possible hit. -/
theorem short_pair {L d H : ℕ} (pos : 0<d) (small : 2*d<L) (short : 2*H<L)
    (w : ℕ → ℤ) (hw : ∀ n, 0≤w n ∧ w n≤1) :
    0≤pairCount L d H w ∧ pairCount L d H w≤1 := by
  have h (x : ℕ) (xl : x<L) := residue_sum xl (show H<L by omega) 0 w
  simp only [Nat.zero_mul, Nat.zero_add, range_zero, sum_empty, zero_add] at h
  unfold pairCount
  rw [h d (by omega),h (L-d) (by omega),if_neg (show ¬L-d≤H by omega),add_zero]
  split_ifs <;> first | exact hw _ | decide

/-- A half-period cutoff sends opposite residue classes to one window
of the earlier periodic sieve. This holds for any even site weights. -/
theorem pair_window {M L d : ℕ} (W : ZMod M → ℤ) (even : ∀ z, W (-z)=W z)
    (c : ZMod M) (unit : c*L=1) (pos : 0<d) (small : 2*d<L) (k : ℕ) :
    fiber L d (k*L+L/2) (fun n => W (c*n)) +
      fiber L (L-d) (k*L+L/2) (fun n => W (c*n)) = window W (c*d) k := by
  have lt : d<L := by omega
  have rem : L/2<L := by omega
  rw [residue_sum lt rem, residue_sum (show L-d<L by omega) rem,
    if_pos (show d≤L/2 by omega), if_neg (show ¬L-d≤L/2 by omega), add_zero]
  rw [← sum_range_succ (fun j : ℕ => W (c*((j*L+d : ℕ) : ZMod M))),
    sum_range_succ']
  unfold window
  rw [sum_add_distrib]
  have right (i : ℕ) : W (c*((i*L+(L-d) : ℕ) : ZMod M)) =
      W (c*d-(i+1 : ℕ)) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub lt.le, ← even (c*d-(i+1 : ℕ))]
    congr 1
    push_cast
    linear_combination ((i : ZMod M)+1)*unit
  have left (i : ℕ) : W (c*(((i+1)*L+d : ℕ) : ZMod M)) =
      W (c*d+(i+1 : ℕ)) := by
    congr 1
    push_cast
    linear_combination ((i : ZMod M)+1)*unit
  change ((∑ i ∈ range k, W (c*(((i+1)*L+d : ℕ) : ZMod M))) + W (c*((0*L+d : ℕ) : ZMod M))) +
      (∑ i ∈ range k, W (c*((i*L+(L-d) : ℕ) : ZMod M))) = _
  simp only [left, right, Nat.zero_mul, Nat.zero_add]
  abel

end FenetresCorrelation687
#print axioms FenetresCorrelation687.pair_window
#print axioms FenetresCorrelation687.remainder_error
#print axioms FenetresCorrelation687.short_pair
