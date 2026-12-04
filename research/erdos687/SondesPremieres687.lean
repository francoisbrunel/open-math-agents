import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace SondesPremieres687
open Finset

/-- Every label is a set of probes it hits. A pair of labels may itself
be used as one label to test two affine probes at the same prime. -/
theorem hit_count {ι : Type*} (Q : Finset ι) (rows : ι → Finset ℕ) :
    (∑ q ∈ Q, (rows q).card)^2 ≤
      (Q.biUnion rows).card * ∑ q ∈ Q, ∑ r ∈ Q, (rows q ∩ rows r).card := by
  classical
  let U := Q.biUnion rows
  let w (n : ℕ) (q : ι) : ℕ := if n ∈ rows q then 1 else 0
  let N (n : ℕ) := ∑ q ∈ Q, w n q
  have inU (q : ι) (hq : q ∈ Q) : rows q ⊆ U :=
    fun _ hn => mem_biUnion.mpr ⟨q,hq,hn⟩
  have single (q : ι) (hq : q ∈ Q) :
      ∑ n ∈ U, w n q = (rows q).card := by
    change (∑ n ∈ U, if n ∈ rows q then 1 else 0) = _
    rw [← sum_filter]
    have same : U.filter (· ∈ rows q) = rows q := by
      ext n
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inU q hq h,h⟩⟩
    rw [same]
    simp
  have double (q r : ι) (hq : q ∈ Q) :
      ∑ n ∈ U, w n q*w n r = (rows q ∩ rows r).card := by
    have eqw (n : ℕ) : w n q*w n r = if n ∈ rows q ∩ rows r then 1 else 0 := by
      by_cases h : n ∈ rows q <;> by_cases k : n ∈ rows r <;> simp [w,h,k]
    simp_rw [eqw]
    rw [← sum_filter]
    have same : U.filter (· ∈ rows q ∩ rows r) = rows q ∩ rows r := by
      ext n
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inU q hq (mem_inter.mp h).1,h⟩⟩
    rw [same]
    simp
  have first : ∑ n ∈ U, N n = ∑ q ∈ Q, (rows q).card := by
    unfold N
    rw [sum_comm]
    exact sum_congr rfl single
  have second : ∑ n ∈ U, (N n)^2 = ∑ q ∈ Q, ∑ r ∈ Q, (rows q ∩ rows r).card := by
    simp only [N,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_comm]
    exact sum_congr rfl (fun r _ => by simpa only [Nat.mul_comm] using double q r hq)
  rw [← first,← second]
  exact sq_sum_le_card_mul_sum_sq

/-- Ring cancellation turns an incidence at the probe b+t*s into
one congruence on the prime parameter s when t is invertible. -/
theorem probe_class (q t b s r : ℕ) (cop : q.Coprime t)
    (eqn : b+t*s ≡ b+t*r [MOD q]) : s ≡ r [MOD q] :=
  Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' b eqn)

end SondesPremieres687
#print axioms SondesPremieres687.hit_count
#print axioms SondesPremieres687.probe_class
