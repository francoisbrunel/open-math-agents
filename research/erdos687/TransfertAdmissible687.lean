import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TransfertAdmissible687
open Finset

def misses (S : Finset ℕ) (q : ℕ) : Prop :=
  ∃ c < q, ∀ n ∈ S, n % q ≠ c

/-- Removing a least frequent residue costs at most one q-th of the set. -/
theorem thin_one (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ T ⊆ S, misses T q ∧ (S.card : ℚ)*(1-1/(q:ℚ)) ≤ T.card := by
  classical
  let fiber := fun c => S.filter fun n => n % q = c
  obtain ⟨c,hc,hm⟩ := (range q).exists_min_image (fun c => (fiber c).card)
    (nonempty_range_iff.mpr hq.ne')
  have total : S.card = ∑ c ∈ range q, (fiber c).card :=
    card_eq_sum_card_fiberwise (f := fun n => n % q)
      (fun n _ => mem_range.mpr (Nat.mod_lt n hq))
  have bound : q * (fiber c).card ≤ S.card := by
    rw [total]
    simpa using sum_le_sum hm
  let T := S \ fiber c
  have eq : T.card + (fiber c).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨T, sdiff_subset, ⟨c,mem_range.mp hc,?_⟩,?_⟩
  · intro n hn he
    exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,he⟩)
  · have hb : (q:ℚ) * (fiber c).card ≤ S.card := by exact_mod_cast bound
    have he : (T.card:ℚ) + (fiber c).card = S.card := by exact_mod_cast eq
    have hp : (0:ℚ) < q := by exact_mod_cast hq
    rw [mul_sub,mul_one,mul_one_div]
    have hf := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hb :
      ((fiber c).card:ℚ) * q ≤ S.card)
    linarith

/-- Successively completing the missing local conditions preserves the
product proportion, even for an arbitrary starting set. -/
theorem thin (qs : List ℕ) (S : Finset ℕ) (pos : ∀ q ∈ qs, 0 < q) :
    ∃ T ⊆ S, (∀ q ∈ qs, misses T q) ∧
      (S.card : ℚ) * (qs.map (fun q : ℕ => 1-1/(q:ℚ))).prod ≤ T.card := by
  induction qs generalizing S with
  | nil => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | cons q qs ih =>
    have hq := pos q (by simp)
    have tail : ∀ r ∈ qs, 0 < r := fun r hr => pos r (List.mem_cons_of_mem _ hr)
    obtain ⟨U,hu,⟨c,hc,hmiss⟩,hsize⟩ := thin_one S hq
    obtain ⟨T,ht,hm,hw⟩ := ih U tail
    refine ⟨T,ht.trans hu,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨c,hc,fun n hn => hmiss n (ht hn)⟩
      · exact hm r hr
    · have hprod : 0 ≤ (qs.map (fun r : ℕ => 1-1/(r:ℚ))).prod := by
        apply List.prod_nonneg
        intro v hv
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
        have hr1 : (1:ℚ) ≤ r := by exact_mod_cast tail r hr
        exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ)<r)).mpr (by linarith))
      simpa only [List.map_cons,List.prod_cons,←mul_assoc] using
        (mul_le_mul_of_nonneg_right hsize hprod).trans hw

/-- Finite admissible-set comparison for one translated quotient interval.
The cap R may be any valid bound on admissible subsets of this interval. -/
theorem row_cap (N p R : ℕ) (S : Finset ℕ) (inside : S ⊆ range N)
    (prior : ∀ q, q.Prime → q < p → misses S q)
    (cap : ∀ T ⊆ range N, (∀ q, q.Prime → misses T q) → T.card ≤ R) :
    let qs := ((range (N+1)).filter (fun q => q.Prime ∧ p ≤ q)).toList
    (S.card:ℚ) * (qs.map (fun q : ℕ => 1-1/(q:ℚ))).prod ≤ R := by
  classical
  dsimp only
  let Q := (range (N+1)).filter (fun q => q.Prime ∧ p ≤ q)
  have hp : ∀ q ∈ Q.toList, 0 < q := by
    intro q hq
    exact (mem_filter.mp (mem_toList.mp hq)).2.1.pos
  obtain ⟨T,ht,hmiss,hw⟩ := thin Q.toList S hp
  have admissible : ∀ q, q.Prime → misses T q := by
    intro q prime
    by_cases small : q < p
    · obtain ⟨c,hc,hm⟩ := prior q prime small
      exact ⟨c,hc,fun n hn => hm n (ht hn)⟩
    by_cases inRange : q ≤ N
    · exact hmiss q (mem_toList.mpr (mem_filter.mpr
        ⟨mem_range.mpr (by omega),prime,by omega⟩))
    · refine ⟨N,by omega,?_⟩
      intro n hn
      have h := mem_range.mp (inside (ht hn))
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  exact hw.trans (by exact_mod_cast cap T (ht.trans inside) admissible)

/-- Solve the integrated necessary inequality for the interval exponent. -/
theorem exponent {C θ : ℝ} (hc : 0 < C) (hθ : 1 < θ)
    (budget : 2*Real.log (2/C)-(2-C) ≤ C*Real.log (1/(θ-1))) :
    θ ≤ 1 + Real.exp ((2-C-2*Real.log (2/C))/C) := by
  rw [one_div,Real.log_inv] at budget
  have h : Real.log (θ-1) ≤ (2-C-2*Real.log (2/C))/C :=
    (le_div_iff₀ hc).mpr (by nlinarith)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by linarith)] at he
  linarith

theorem elliott_exponent : Real.exp (1-2*Real.log 2) = Real.exp 1/4 := by
  rw [Real.exp_sub,two_mul,Real.exp_add,Real.exp_log (by norm_num)]
  norm_num

theorem margin : (183/100:ℚ)/249 < (2-183/100)^2/(2+183/100) := by norm_num

theorem local_margin :
    let u : ℚ := 249/250
    let D : ℚ := 363/200
    let r := 2*u^2/D
    1 < r ∧ 0 < 4*(r-1)/(r+1) + D/u - 2 := by norm_num

theorem global_log_margin :
    (183/100:ℝ)*Real.log (250/249) <
      2*Real.log (200/183) - (2-183/100) := by
  have hlo := Real.sum_range_le_log_div (x := (17/383:ℝ)) (by norm_num) (by norm_num) 1
  have hhi := Real.log_le_sub_one_of_pos (x := (250/249:ℝ)) (by norm_num)
  norm_num [Finset.sum_range_succ] at hlo
  linarith

theorem local_log_margin :
    0 < 2*Real.log (82668/75625) + (363/200:ℝ)/(249/250)-2 := by
  have hlo := Real.sum_range_le_log_div (x := (7043/158293:ℝ)) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at hlo
  linarith

end TransfertAdmissible687
#print axioms TransfertAdmissible687.thin_one
#print axioms TransfertAdmissible687.thin
#print axioms TransfertAdmissible687.row_cap
#print axioms TransfertAdmissible687.exponent
#print axioms TransfertAdmissible687.elliott_exponent
#print axioms TransfertAdmissible687.margin
#print axioms TransfertAdmissible687.local_margin
#print axioms TransfertAdmissible687.global_log_margin
#print axioms TransfertAdmissible687.local_log_margin
