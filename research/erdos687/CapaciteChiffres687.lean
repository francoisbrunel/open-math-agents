import ChargePonderee687
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace CapaciteChiffres687
open Finset ChargePonderee687

abbrev base : ℕ := 2097152
abbrev guardBit : ℕ := 1048576

def poly (p : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range p, f i * base^i
def ones (p : ℕ) := ((1 <<< (21*p))-1)/(base-1)
def packed (p : ℕ) : Table → ℕ
  | [] => 0
  | v::vs => (v.2 <<< (21*(v.1%p))) + packed p vs

private theorem sh (w r : ℕ) : w <<< (21*r) = w*base^r := by
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

private theorem poly_add (p : ℕ) (f g : ℕ → ℕ) :
    poly p (fun i => f i+g i) = poly p f + poly p g := by
  simp [poly,add_mul,sum_add_distrib]

private theorem poly_const (p c : ℕ) : poly p (fun _ => c) = c*poly p (fun _ => 1) := by
  simp [poly,mul_sum]

private theorem first (p : ℕ) (f : ℕ → ℕ) :
    poly (p+1) f = f 0 + base*poly p (fun i => f (i+1)) := by
  unfold poly
  rw [sum_range_succ',mul_sum]
  simp [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm]

private theorem geom (p : ℕ) : ones p = poly p (fun _ => 1) := by
  have eqn (t : ℕ) : (base-1)*poly t (fun _ => 1)+1 = base^t := by
    induction t with
    | zero => simp [poly]
    | succ t ih =>
      rw [first,pow_succ,← ih]
      simp only [base,Nat.reduceSub]
      omega
  have h := eqn p
  rw [ones,sh,one_mul]
  simp only [base,Nat.reduceSub] at h ⊢
  omega

private theorem correct (p : ℕ) (hp : 0<p) (L : Table) :
    packed p L = poly p (fun i => load p i L) := by
  induction L with
  | nil => simp [packed,poly,load]
  | cons v vs ih =>
    change (v.2 <<< (21*(v.1%p))) + packed p vs =
      poly p (fun i => (if v.1%p=i then v.2 else 0)+load p i vs)
    rw [sh,ih,poly_add]
    congr 1
    unfold poly
    simp only [ite_mul,zero_mul]
    rw [sum_ite_eq]
    simp [Nat.mod_lt _ hp]

private theorem bit_at (p r : ℕ) (f : ℕ → ℕ) (hr : r<p)
    (small : ∀ i<p, f i < base) :
    (poly p f).testBit (21*r+20) = (f r).testBit 20 := by
  induction p generalizing r f with
  | zero => omega
  | succ p ih =>
    rw [first]
    let t := poly p (fun i => f (i+1))
    have h0 := small 0 (by omega)
    change f 0 < 2097152 at h0
    cases r with
    | zero =>
      change (f 0+2097152*t).testBit 20 = (f 0).testBit 20
      have low : (f 0+2097152*t) % 2^21 = f 0 := by
        change (f 0+2097152*t)%2097152 = f 0
        omega
      simpa only [Nat.testBit_mod_two_pow,show decide (20<21) = true by decide,Bool.true_and] using
        congrArg (fun v : ℕ => v.testBit 20) low
    | succ r =>
      have div : (f 0+2097152*t)/2^21=t := by
        change (f 0+2097152*t)/2097152=t
        omega
      rw [show 21*(r+1)+20=(21*r+20)+21 by omega,Nat.testBit_add,div]
      exact ih r _ (by omega) (fun i hi => small (i+1) (by omega))

def check (p c : ℕ) (L : Table) : Bool :=
  ((packed p L+(guardBit-1-c)*ones p) &&& (guardBit*ones p)) == 0

theorem bound (p c : ℕ) (L : Table) (hp : 0<p) (hc : c<guardBit)
    (size : total L < guardBit) (ok : check p c L = true) (r : ℕ) (hr : r<p) :
    load p r L ≤ c := by
  have leTotal (u : ℕ) (T : Table) : load p u T ≤ total T := by
    induction T with
    | nil => rfl
    | cons v vs ih =>
      simp only [load,total]
      split <;> omega
  let bias := guardBit-1-c
  let f (i : ℕ) := load p i L + bias
  have small (i : ℕ) (_ : i<p) : f i < base := by
    have h := leTotal i L
    dsimp [f,bias,guardBit,base] at *
    omega
  have vals : packed p L+bias*ones p = poly p f := by
    rw [correct p hp,geom,←poly_const,←poly_add]
  have mask : guardBit*ones p = poly p (fun _ => guardBit) := by
    rw [geom]
    exact (poly_const p guardBit).symm
  have zero : ((packed p L+bias*ones p) &&& (guardBit*ones p)) = 0 := beq_iff_eq.mp ok
  have h := congrArg (fun v : ℕ => v.testBit (21*r+20)) zero
  change (((packed p L+bias*ones p) &&& (guardBit*ones p)).testBit (21*r+20)) = _ at h
  rw [Nat.testBit_and,vals,mask,bit_at _ _ _ hr small,
    bit_at _ _ _ hr (fun _ _ => by decide)] at h
  have high : guardBit.testBit 20 = true := by decide
  have bad : (f r).testBit 20 = false := by
    simpa [high] using h
  have top := small r hr
  rw [Nat.testBit_eq_decide_div_mod_eq] at bad
  simp only [decide_eq_false_iff_not,Nat.reducePow] at bad
  dsimp [f,bias,base,guardBit] at top bad hc ⊢
  omega

end CapaciteChiffres687
#print axioms CapaciteChiffres687.bound
