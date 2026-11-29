import FenetresCorrelation687
import ChoixPhases687
import DensiteFenetres687

namespace TransfertCorrelation687
open CorrelationCentre687 FenetresCorrelation687 Finset

def moment {p q : ℕ} (a : ZMod p) (b : ZMod q) (w : ℕ → ℤ) (H : ℕ) : ℤ :=
  ∑ n ∈ range (H+1), signRow a n * signRow b n * w n

private theorem one_fiber {L d : ℕ} [NeZero L] (hd : d<L) (H : ℕ) (w : ℕ → ℤ) :
    (∑ n ∈ range (H+1), hit (d : ZMod L) n * w n) = fiber L d H w := by
  unfold hit fiber
  apply sum_congr rfl
  intro n _
  simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hd]
  split_ifs <;> simp

private theorem rows {p q u v : ℕ} [NeZero p] [NeZero q] (co : p.Coprime q)
    (up : 0<u) (ul : u<p*q) (vp : 0<v) (vl : v<p*q) (a : ZMod p) (b : ZMod q)
    (A : ((u : ZMod p),(u : ZMod q)) = (a,b)) (B : ((v : ZMod p),(v : ZMod q)) = (a,-b))
    (H : ℕ) (w : ℕ → ℤ) :
    moment a b w H = pairCount (p*q) u H w - pairCount (p*q) v H w := by
  let E := ZMod.chineseRemainder co
  have U : E.symm (a,b) = (u : ZMod (p*q)) := by
    apply E.injective
    rw [E.apply_symm_apply, map_natCast]
    exact A.symm
  have V : E.symm (a,-b) = (v : ZMod (p*q)) := by
    apply E.injective
    rw [E.apply_symm_apply, map_natCast]
    exact B.symm
  have negU : E.symm (-a,-b) = ((p*q-u : ℕ) : ZMod (p*q)) := by
    rw [Nat.cast_sub ul.le,ZMod.natCast_self,zero_sub,←U]
    simpa using E.symm.map_neg (a,b)
  have negV : E.symm (-a,b) = ((p*q-v : ℕ) : ZMod (p*q)) := by
    rw [Nat.cast_sub vl.le,ZMod.natCast_self,zero_sub,←V]
    simpa using E.symm.map_neg (a,-b)
  have eqn (n : ℕ) : signRow a n * signRow b n * w n =
      (hit (u : ZMod (p*q)) n*w n + hit ((p*q-u : ℕ) : ZMod (p*q)) n*w n) -
      (hit (v : ZMod (p*q)) n*w n + hit ((p*q-v : ℕ) : ZMod (p*q)) n*w n) := by
    unfold signRow
    rw [sub_mul, mul_sub, mul_sub]
    simp only [joint co, ←U, ←V, ←negU, ←negV, E]
    ring
  simp only [moment,eqn,sum_sub_distrib,sum_add_distrib,one_fiber ul,one_fiber vl,
    one_fiber (show p*q-u<p*q by omega),one_fiber (show p*q-v<p*q by omega),pairCount]

/-- At any cutoff, two protected rows can reproduce any prescribed
window difference in a dilated even sieve to within one. -/
theorem realize {M p q : ℕ} [NeZero M] (pp : p.Prime) (qp : q.Prime)
    (large : 8*M<p) (ordered : p<q) (c half d₁ d₂ : ZMod M)
    (unit : c*(p*q : ℕ)=1) (two : 2*half=1)
    (W : ZMod M → ℤ) (even : ∀ z, W (-z)=W z) (hw : ∀ z, 0≤W z ∧ W z≤1)
    (k r : ℕ) (hr : r<p*q) :
    ∃ (a : ZMod p) (b : ZMod q), a≠0 ∧ b≠0 ∧
      |moment a b (fun n => W (c*n)) (k*(p*q)+r) - (window W d₁ k-window W d₂ k)| ≤ 1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact q.Prime := ⟨qp⟩
  obtain ⟨s,t,sp,sl,tp,tl,positive,small,phaseU,phaseV⟩ :=
    ChoixPhases687.phases large ordered c half d₁ d₂ unit two
  have Upos : 0<t*q+s*p := by omega
  have Vsmall : 2*(t*q-s*p)<p*q := by omega
  have sub : s*p ≤ t*q := by omega
  have dis : (q : ZMod p)≠0 := fun eqn => ordered.ne
    ((Nat.prime_dvd_prime_iff_eq pp qp).mp ((ZMod.natCast_eq_zero_iff q p).mp eqn))
  have sm {d n : ℕ} (h : 0<n) (lt : n<d) : (n : ZMod d)≠0 := by
    intro e
    have dv := (ZMod.natCast_eq_zero_iff n d).mp e
    exact lt.not_ge (Nat.le_of_dvd h dv)
  let a : ZMod p := t*q
  let b : ZMod q := s*p
  refine ⟨a,b,mul_ne_zero (sm (by omega) (by omega)) dis,
    mul_ne_zero (sm sp (by omega)) (sm pp.pos ordered),?_⟩
  have A : (((t*q+s*p : ℕ) : ZMod p),((t*q+s*p : ℕ) : ZMod q)) = (a,b) := by
    simp [a,b,Nat.cast_add,Nat.cast_mul]
  have B : (((t*q-s*p : ℕ) : ZMod p),((t*q-s*p : ℕ) : ZMod q)) = (a,-b) := by
    simp [a,b,Nat.cast_sub sub,Nat.cast_mul]
  have corr := rows ((Nat.coprime_primes pp qp).mpr ordered.ne) Upos (by omega) positive
    (show t*q-s*p<p*q by omega) a b A B (k*(p*q)+r) (fun n => W (c*n))
  rw [corr]
  have err := remainder_error Upos small positive Vsmall hr k (fun n => W (c*n)) (fun n => hw _)
  unfold pairCount at err ⊢
  rwa [pair_window W even c unit Upos small, pair_window W even c unit positive Vsmall, phaseU, phaseV] at err

/-- A single empty window forces a large signed correlation at any
remainder. The loss of one unit is the largest endpoint correction. -/
theorem from_gap {M p q : ℕ} [NeZero M] (pp : p.Prime) (qp : q.Prime)
    (large : 8*M<p) (ordered : p<q) (c half d : ZMod M)
    (unit : c*(p*q : ℕ)=1) (two : 2*half=1)
    (W : ZMod M → ℤ) (even : ∀ z, W (-z)=W z) (hw : ∀ z, 0≤W z ∧ W z≤1)
    (k r : ℕ) (hr : r<p*q) (gap : window W d k=0) :
    ∃ (a : ZMod p) (b : ZMod q), a≠0 ∧ b≠0 ∧
      (2*(k:ℤ)+1)*(∑ t, W t) ≤ (M:ℤ)*(moment a b (fun n => W (c*n)) (k*(p*q)+r)+1) := by
  obtain ⟨best,avg⟩ := DensiteFenetres687.average W k
  obtain ⟨a,b,ha,hb,err⟩ := realize pp qp large ordered c half best d unit two W even hw k r hr
  rw [gap,sub_zero,abs_le] at err
  exact ⟨a,b,ha,hb,avg.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))⟩

end TransfertCorrelation687
#print axioms TransfertCorrelation687.realize
#print axioms TransfertCorrelation687.from_gap
