import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace CorrelationCentre687
open Finset

private def tick (a t : ℕ) : ℤ := if t = a then 1 else 0
private def step (a t : ℕ) : ℤ := if a ≤ t then 1 else 0

private theorem count {L a : ℕ} (pos : 0 < a) (lt : a < L) (h : ℕ) :
    (∑ j ∈ range h, (tick a ((j+1)%L) - tick 0 ((j+1)%L))) = step a (h%L) := by
  induction h with
  | zero => simp [step, pos.not_ge]
  | succ h ih =>
    rw [sum_range_succ, ih]
    change step a (h%L) + (tick a ((h+1)%L) - tick 0 ((h+1)%L)) = step a ((h+1)%L)
    rw [← Nat.mod_add_mod h L 1]
    have hl := Nat.mod_lt h (show 0<L by omega)
    by_cases wrap : h%L + 1 = L
    · rw [wrap, Nat.mod_self]
      simp [step, tick, show a ≤ h%L by omega, show ¬a≤0 by omega, show 0≠a by omega]
    · rw [Nat.mod_eq_of_lt (show h%L+1<L by omega)]
      have inc (t : ℕ) : step a t + (tick a (t+1) - tick 0 (t+1)) = step a (t+1) := by
        rcases lt_trichotomy a (t+1) with below|atStep|above
        · simp [step,tick,show a≤t by omega,below.le,Ne.symm below.ne]
        · subst a
          simp [tick,step]
        · simp [step,tick,show ¬a≤t by omega,above.not_ge,above.ne]
      exact inc (h%L)

private theorem pair_room {L a b t : ℕ} (la : a<L) (lb : b<L) :
    |step a t + step (L-a) t - step b t - step (L-b) t| ≤ 1 := by
  unfold step
  rw [abs_le]
  split_ifs <;> constructor <;> omega

def hit {L : ℕ} (a : ZMod L) (j : ℕ) : ℤ := if (j : ZMod L) = a then 1 else 0

def signRow {p : ℕ} (a : ZMod p) (j : ℕ) : ℤ := hit a j - hit (-a) j

private theorem hit_val {L : ℕ} [NeZero L] (a : ZMod L) (j : ℕ) :
    hit a j = tick a.val (j%L) := by
  have e : (j : ZMod L) = a ↔ j%L = a.val := by
    rw [← ZMod.val_natCast]
    exact (ZMod.val_injective L).eq_iff.symm
  simp [hit,tick,e]

private theorem antipodes {L : ℕ} [NeZero L] (u v : ZMod L) (hu : u≠0) (hv : v≠0) (h : ℕ) :
    |∑ j ∈ range h, (hit u (j+1) + hit (-u) (j+1) - hit v (j+1) - hit (-v) (j+1))| ≤ 1 := by
  let _ : NeZero u := ⟨hu⟩
  let _ : NeZero v := ⟨hv⟩
  have pu : 0<u.val := Nat.pos_of_ne_zero (fun e => hu ((ZMod.val_eq_zero u).mp e))
  have pv : 0<v.val := Nat.pos_of_ne_zero (fun e => hv ((ZMod.val_eq_zero v).mp e))
  have lu := ZMod.val_lt u
  have lv := ZMod.val_lt v
  simp only [hit_val, ZMod.val_neg_of_ne_zero]
  let f (a j : ℕ) := tick a ((j+1)%L) - tick 0 ((j+1)%L)
  have transform (j : ℕ) :
      tick u.val ((j+1)%L)+tick (L-u.val) ((j+1)%L)-tick v.val ((j+1)%L)-tick (L-v.val) ((j+1)%L)
        = f u.val j + f (L-u.val) j - f v.val j - f (L-v.val) j := by dsimp [f]; ring
  simp only [transform, sum_sub_distrib, sum_add_distrib]
  dsimp only [f]
  rw [count pu lu, count (show 0<L-u.val by omega) (show L-u.val<L by omega),
      count pv lv, count (show 0<L-v.val by omega) (show L-v.val<L by omega)]
  exact pair_room lu lv

theorem joint {p q : ℕ} (cop : p.Coprime q) (a : ZMod p) (b : ZMod q) (n : ℕ) :
    hit a n * hit b n = hit ((ZMod.chineseRemainder cop).symm (a,b)) n := by
  have e : (n : ZMod (p*q)) = (ZMod.chineseRemainder cop).symm (a,b) ↔
      (n : ZMod p) = a ∧ (n : ZMod q) = b := by
    rw [← (ZMod.chineseRemainder cop).injective.eq_iff]
    simp [Prod.ext_iff]
  unfold hit
  simp only [e]
  split_ifs <;> simp_all

/-- Uniformly in the protected rows and in the length of the centered
prefix, the off-diagonal signed correlation is at most one. -/
theorem correlation {p q : ℕ} [NeZero p] [NeZero q] (cop : p.Coprime q)
    (a : ZMod p) (b : ZMod q) (ha : a≠0) (h : ℕ) :
    |∑ j ∈ range h, signRow a (j+1) * signRow b (j+1)| ≤ 1 := by
  let E := ZMod.chineseRemainder cop
  let u := E.symm (a,b)
  let v := E.symm (a,-b)
  have un : u≠0 := fun eqn => ha (by simpa [u] using congrArg (fun t => (E t).1) eqn)
  have vn : v≠0 := fun eqn => ha (by simpa [v] using congrArg (fun t => (E t).1) eqn)
  have negU : E.symm (-a,-b) = -u := by simpa [u] using E.symm.map_neg (a,b)
  have negV : E.symm (-a,b) = -v := by simpa [v] using E.symm.map_neg (a,-b)
  have point (n : ℕ) : signRow a n * signRow b n =
      hit u n + hit (-u) n - hit v n - hit (-v) n := by
    unfold signRow
    rw [sub_mul, mul_sub, mul_sub]
    simp only [joint cop, ←negU, ←negV, u, v, E]
    ring
  simp only [point]
  exact antipodes u v un vn h

end CorrelationCentre687
#print axioms CorrelationCentre687.correlation
