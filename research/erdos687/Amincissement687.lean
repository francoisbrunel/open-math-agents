import Mathlib.Tactic

namespace Amincissement687
noncomputable section
open Finset

/-- A linear combination of values at consecutive points on a geometric grid. -/
def extrapolate : List ℝ → (ℕ → ℝ) → ℕ → ℝ
  | [], F, j => F j
  | c :: cs, F, j =>
    (c * extrapolate cs F (j+1) - extrapolate cs F j) / (c-1)

def response (cs : List ℝ) (v : ℝ) : ℝ :=
  (cs.map fun c => (c*v-1)/(c-1)).prod

def amplification (cs : List ℝ) : ℝ :=
  (cs.map fun c => (c+1)/(c-1)).prod

/-- On a single exponential the filter acts diagonally. -/
theorem diagonal (cs : List ℝ) (a v : ℝ) (j : ℕ) :
    extrapolate cs (fun i => a * v^i) j = a * v^j * response cs v := by
  induction cs generalizing j with
  | nil => simp [extrapolate,response]
  | cons c cs ih =>
    simp only [extrapolate, ih, response, List.map_cons, List.prod_cons, pow_succ, div_eq_mul_inv]
    ring

/-- The samples may themselves be arbitrary weighted histograms. -/
theorem histogram {α : Type*} (S : Finset α) (a v : α → ℝ) (cs : List ℝ) (j : ℕ) :
    extrapolate cs (fun i => ∑ n ∈ S, a n * (v n)^i) j =
      ∑ n ∈ S, a n * (v n)^j * response cs (v n) := by
  induction cs generalizing j with
  | nil => simp [extrapolate,response]
  | cons c cs ih =>
    simp only [extrapolate, ih, mul_sum, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro n _
    simp only [response,List.map_cons,List.prod_cons,pow_succ,div_eq_mul_inv]
    ring

/-- Only the specified m+1 samples must be controlled. -/
theorem stability (cs : List ℝ) (F G : ℕ → ℝ) (err : ℝ) (j : ℕ)
    (positive : ∀ c ∈ cs, 1 < c)
    (close : ∀ i ≤ cs.length, |F (j+i)-G (j+i)| ≤ err) :
    |extrapolate cs F j - extrapolate cs G j| ≤ amplification cs * err := by
  induction cs generalizing j with
  | nil => simpa [extrapolate,amplification] using close 0 (by simp)
  | cons c cs ih =>
    have hc := positive c (by simp)
    have tail : ∀ v ∈ cs, 1 < v := fun v hv => positive v (List.mem_cons_of_mem _ hv)
    have left := ih j tail (fun i hi => close i (by simp only [List.length_cons]; omega))
    have right := ih (j+1) tail (fun i hi => by
      simpa only [show j+1+i = j+(i+1) by omega] using close (i+1) (by simpa using hi))
    simp only [extrapolate, ← sub_div]
    rw [show c * extrapolate cs F (j+1) - extrapolate cs F j -
       (c * extrapolate cs G (j+1) - extrapolate cs G j) =
       c*(extrapolate cs F (j+1)-extrapolate cs G (j+1)) -
       (extrapolate cs F j-extrapolate cs G j) by ring, abs_div, abs_of_pos (sub_pos.mpr hc)]
    apply (div_le_iff₀ (sub_pos.mpr hc)).mpr
    calc
      _ ≤ |c*(extrapolate cs F (j+1)-extrapolate cs G (j+1))| +
        |extrapolate cs F j-extrapolate cs G j| := abs_sub ..
      _ ≤ c*(amplification cs*err) + amplification cs*err := by
        rw [abs_mul,abs_of_pos (by linarith : 0<c)]
        exact add_le_add (mul_le_mul_of_nonneg_left right (by linarith)) left
      _ = _ := by
        simp only [amplification,List.map_cons,List.prod_cons]
        field_simp [show c-1 ≠ 0 by linarith]

theorem response_one (cs : List ℝ) (positive : ∀ c ∈ cs, 1 < c) :
    response cs 1 = 1 := by
  induction cs with
  | nil => simp [response]
  | cons c cs ih =>
    have hc := positive c (by simp)
    have h := ih (fun v hv => positive v (List.mem_cons_of_mem _ hv))
    simpa [response,show c-1 ≠ 0 by linarith] using h

theorem root (cs : List ℝ) {b : ℝ} (hb : b ≠ 0) {z : ℕ} (member : b^z ∈ cs) :
    response cs ((b⁻¹)^z) = 0 := by
  induction cs with
  | nil => simp at member
  | cons c cs ih =>
    rcases List.mem_cons.mp member with eq|tail
    · subst c
      simp [response,inv_pow,hb]
    · change _ * response cs ((b⁻¹)^z) = 0
      rw [ih tail,mul_zero]

/-- Beyond the last root the damped response is bounded independently
of the number of hits, including at a common anchor of all rows. -/
theorem tail_bound (cs : List ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hc : ∀ c ∈ cs, 1<c ∧ c*v ≤ 1) :
    |response cs v| * (cs.map (fun c => c-1)).prod ≤ 1 := by
  induction cs with
  | nil => simp [response]
  | cons c cs ih =>
    have h := hc c (by simp)
    have tail := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have nonneg : 0 ≤ (cs.map (fun a => a-1)).prod := List.prod_nonneg (by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      exact sub_nonneg.mpr (hc w (List.mem_cons_of_mem _ hw)).1.le)
    change |((c*v-1)/(c-1))*response cs v| * ((c-1)*_) ≤ 1
    rw [abs_mul,abs_div,abs_of_pos (sub_pos.mpr h.1)]
    have small : |c*v-1| ≤ 1 := abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith [h.1] : 0≤c) hv], by linarith [h.2]⟩
    calc
      _ = |c*v-1| * (|response cs v| * (cs.map (fun a => a-1)).prod) := by
        have cancel (x y d u : ℝ) (hd : d ≠ 0) : x/d*y*(d*u) = x*(y*u) := by
          field_simp [hd]
        exact cancel _ _ _ _ (by linarith [h.1])
      _ ≤ 1 * 1 := mul_le_mul small tail (mul_nonneg (abs_nonneg _) nonneg) (by norm_num)
      _ = 1 := one_mul _

/-- Uniform accuracy on every histogram, including a profile with
all prime classes intersecting at a single point. -/
theorem recover {α : Type*} (S : Finset α) (z : α → ℕ) (cs : List ℝ) (m : ℕ)
    (b s : ℝ) (hb : 1 < b) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (positive : ∀ c ∈ cs, 1 < c)
    (roots : ∀ i, 0 < i → i ≤ m → b^i ∈ cs)
    (upper : ∀ c ∈ cs, c ≤ b^m)
    (den : 1 ≤ (cs.map (fun c => c-1)).prod) :
    |extrapolate cs (fun j => ∑ n ∈ S, (s * (b⁻¹)^j)^(z n)) 0 -
      ((S.filter fun n => z n = 0).card : ℝ)| ≤ S.card * s^(m+1) := by
  classical
  have bp : 0 < b := by linarith
  have form : (fun j => ∑ n ∈ S, (s * (b⁻¹)^j)^(z n)) =
      (fun j => ∑ n ∈ S, s^(z n) * ((b⁻¹)^(z n))^j) := by
    funext j
    apply sum_congr rfl
    intro n _
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j]
  rw [form,histogram]
  simp only [pow_zero,mul_one]
  rw [show ((S.filter fun n => z n = 0).card : ℝ) =
      ∑ n ∈ S, (if z n = 0 then (1:ℝ) else 0) by simp]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S, |s ^ z n * response cs (b⁻¹ ^ z n) - (if z n = 0 then 1 else 0)| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ _n ∈ S, s^(m+1) := by
      apply sum_le_sum
      intro n _
      by_cases hz : z n = 0
      · simp [hz,response_one cs positive, pow_nonneg hs]
      simp only [hz,ite_false,sub_zero,abs_mul,abs_of_nonneg (pow_nonneg hs _)]
      by_cases hsmall : z n ≤ m
      · rw [root cs bp.ne' (roots _ (Nat.pos_of_ne_zero hz) hsmall),abs_zero,mul_zero]
        positivity
      have order : b^m ≤ b^(z n) := pow_le_pow_right₀ hb.le (by omega)
      have bound := tail_bound cs ((b⁻¹)^(z n)) (by positivity)
        (fun c hc => ⟨positive c hc, by
          rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
          exact (upper c hc).trans order⟩)
      have resp : |response cs ((b⁻¹)^(z n))| ≤ 1 :=
        (le_mul_of_one_le_right (abs_nonneg _) den).trans bound
      calc
        _ ≤ s^(z n) * 1 := mul_le_mul_of_nonneg_left resp (pow_nonneg hs _)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one hs hs1 (by omega)
    _ = _ := by simp

end
end Amincissement687
#print axioms Amincissement687.diagonal
#print axioms Amincissement687.histogram
#print axioms Amincissement687.stability
#print axioms Amincissement687.response_one
#print axioms Amincissement687.root
#print axioms Amincissement687.tail_bound
#print axioms Amincissement687.recover
