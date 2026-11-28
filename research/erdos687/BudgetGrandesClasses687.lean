import StockFinalQuantifie687

namespace BudgetGrandesClasses687
open Filter GainVariable687 Transfert687 SurvieTotale687
open scoped BigOperators

/-- Count the prime classes above the cutoff that are necessary to cover
the entire block. There is no upper bound on their moduli. -/
theorem necessary :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x < p ∧ p.Prime) →
      remaining (survivors x (length (8/125) x) a) E a = ∅ →
      (x:ℝ)*Real.log (Real.log x)/(1750000*Real.log x) ≤ (E.card:ℝ) := by
  let d := (8:ℝ)/125
  have hd : 0 < d := by norm_num [d]
  have hh : d ≤ 1/2 := by norm_num [d]
  have inf := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop)
  filter_upwards [StockFinalQuantifie687.explicit,
    CribleTransfert687.progression_at_reference hd hh, StockFin687.cutoff_properties hd hh,
    inf.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with x supply cap info big hx
  intro a E above empty
  let T := survivors x (length d x) a
  let z := ⌊top d x⌋₊
  let S := survivors z (length d x) a
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have Lbig : 2 ≤ Real.log (x:ℝ) := big
  have Lp : 0 < Real.log (x:ℝ) := by linarith
  have top_le : top d x ≤ (x:ℝ) :=
    div_le_self xp.le (Real.one_le_rpow (by linarith) hd.le)
  have zle : z ≤ x := Nat.floor_le_of_le top_le
  have incl : T ⊆ S := by
    intro n hn
    obtain ⟨hi,avoid⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi,fun p hp => avoid p ?_⟩
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans zle,prime⟩
  have total := finite_loss T E a
  change remaining T E a = ∅ at empty
  rw [empty, Finset.card_empty, zero_add] at total
  have count : (T.card:ℝ) ≤ ∑ p ∈ E, (charge T a p:ℝ) := by exact_mod_cast total
  have charged : (1/50000:ℝ)*stockUnit d x ≤ (E.card:ℝ)*(35*(classUnit d x/x)) := calc
    _ ≤ (T.card:ℝ) := supply a
    _ ≤ _ := count
    _ ≤ ∑ _p ∈ E, 35*(classUnit d x/x) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨gt,prime⟩ := above p hp
      have mono : charge T a p ≤ charge S a p :=
        Finset.card_le_card (Finset.filter_subset_filter _ incl)
      exact (show (charge T a p:ℝ) ≤ charge S a p by exact_mod_cast mono).trans
        (cap a x p le_rfl top_le gt.le prime (zle.trans_lt gt))
    _ = _ := by simp
  have tp : 0 < top d x := div_pos xp (Real.rpow_pos_of_pos Lp _)
  have logp : 0 < Real.log (top d x) := info.1
  have ratio : 1 ≤ (top d x)^2/(Real.log (top d x))^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos logp)).2
    simpa using pow_le_pow_left₀ logp.le
      (show Real.log (top d x) ≤ top d x by linarith [Real.log_le_sub_one_of_pos tp]) 2
  have whole : 1 ≤ length d x :=
    (Nat.le_floor_iff (by positivity)).2 (by simpa using ratio)
  have vp : 0 < classUnit d x :=
    div_pos (by exact_mod_cast (show 0 < length d x by omega)) Lp
  have canceled : (1/50000:ℝ)*(Real.log (Real.log x)/Real.log x) ≤ (E.card:ℝ)*(35/x) := by
    apply (mul_le_mul_iff_right₀ vp).mp
    unfold stockUnit at charged
    convert charged using 1 <;> ring
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp [xp.ne',Lp.ne'] at canceled
  nlinarith only [canceled]

end BudgetGrandesClasses687

#print axioms BudgetGrandesClasses687.necessary
