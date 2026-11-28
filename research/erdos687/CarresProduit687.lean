import Mathlib.Tactic

namespace CarresProduit687
open Finset

def prob (t : ℚ) (x : Bool) : ℚ := if x then t else 1-t
def factor (t : ℚ) (active hit : Bool) : ℚ :=
  if active then (if hit then -1 else t/(1-t)) else 1

private theorem gram_one (t : ℚ) (ht : t ≠ 1) (a b : Bool) :
    (∑ x : Bool, prob t x * factor t a x * factor t b x) =
      if a = b then (if a then t/(1-t) else 1) else 0 := by
  have nz : 1-t ≠ 0 := by intro h; apply ht; linarith
  cases a <;> cases b <;> simp [prob, factor] <;> field_simp [nz] <;> ring

/-- Orthogonality and all diagonal weights of the centered prime factors. -/
theorem gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℚ) (ht : ∀ p, t p ≠ 1) (a b : ι → Bool) :
    (∑ x : ι → Bool, ∏ p, prob (t p) (x p) * factor (t p) (a p) (x p) *
      factor (t p) (b p) (x p)) =
      ∏ p, if a p = b p then (if a p then t p / (1-t p) else 1) else 0 := by
  exact (Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun p x => prob (t p) x * factor (t p) (a p) x * factor (t p) (b p) x)).symm.trans
    (prod_congr rfl fun p _ => gram_one (t p) (ht p) (a p) (b p))

/-- Reverse triangle bound used on the two coefficient arrays in the
degree-d energy calculation. The arrays are normalized by the norm of Q. -/
theorem energy_floor {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    {m k A B : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hkm : k ≤ m)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (am : A ≤ m) (bk : B ≤ k)
    (sa : ∑ i ∈ I, a i ^ 2 = A ^ 2) (sb : ∑ i ∈ I, b i ^ 2 = B ^ 2)
    (diff : m^2-k^2 ≤ A^2-B^2) :
    (m-k)^2 ≤ ∑ i ∈ I, (a i+b i)^2 := by
  have size : m-k ≤ A-B := by
    by_contra! bad
    have hp : 0 < m+k ∨ m+k = 0 := by
      rcases lt_or_eq_of_le (add_nonneg hm hk) with h|h
      · exact Or.inl h
      · exact Or.inr h.symm
    rcases hp with hp|hp
    · by_cases ab : 0 ≤ A-B
      · have l := mul_le_mul_of_nonneg_left (add_le_add am bk) ab
        have h := mul_lt_mul_of_pos_right bad hp
        nlinarith [l,h]
      · have ne : A < B := by linarith
        nlinarith [mul_pos (sub_pos.mpr ne) (by linarith : 0 < B+A),
          mul_nonneg (sub_nonneg.mpr hkm) (add_nonneg hm hk)]
    · linarith
  have cs := sum_mul_sq_le_sq_mul_sq I a b
  rw [sa,sb] at cs
  have cross : -(A*B) ≤ ∑ i ∈ I, a i*b i := by
    by_contra! h
    nlinarith [mul_pos (by linarith : 0 < -(A*B) - ∑ i ∈ I, a i*b i)
      (by nlinarith [mul_nonneg ha hb] : 0 < A*B - ∑ i ∈ I, a i*b i)]
  have expand : ∑ i ∈ I, (a i+b i)^2 = A^2+B^2+2*(∑ i ∈ I, a i*b i) := by
    simp_rw [show ∀ i, (a i+b i)^2 = a i^2+b i^2+2*(a i*b i) from fun i => by ring]
    rw [sum_add_distrib,sum_add_distrib,sa,sb,← mul_sum]
  rw [expand]
  nlinarith [mul_nonneg (by linarith : 0 ≤ A-B-(m-k)) (by linarith : 0 ≤ A-B+(m-k))]

end CarresProduit687
#print axioms CarresProduit687.gram
#print axioms CarresProduit687.energy_floor
