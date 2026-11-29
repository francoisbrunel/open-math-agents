import Mathlib.Tactic

namespace ExclusionBlocCentral687
open Finset

/-- Project away all early choices after the middle rows have been seen.
Each bad set may already allow fully adaptive terminal choices and edits. -/
theorem all_early {ι α : Type*} [DecidableEq α] (early : Finset ι) (bad : ι → Finset α)
    (M a h : ℝ) (rate : ∀ u ∈ early, ((bad u).card:ℝ)≤M*Real.exp (-a))
    (entropy : (early.card:ℝ)≤Real.exp h) (pos : 0≤M) :
    ((early.biUnion bad).card:ℝ)≤M*Real.exp (h-a) := by
  have union : ((early.biUnion bad).card:ℝ) ≤ ∑ u ∈ early, ((bad u).card:ℝ) := by
    exact_mod_cast (card_biUnion_le : (early.biUnion bad).card ≤ ∑ u ∈ early, (bad u).card)
  refine union.trans ((sum_le_sum rate).trans ?_)
  rw [sum_const,nsmul_eq_mul,sub_eq_add_neg,Real.exp_add]
  have hle := mul_le_mul_of_nonneg_right entropy
    (mul_nonneg pos (Real.exp_pos (-a)).le)
  linarith only [hle]

/-- A raw count threshold yields an additive deficit for every successful
middle assignment, independently of the initial owner of each site. -/
theorem deficit (old alive reserve : ℕ) (survival demand penalty : ℚ)
    (initial : demand ≤ old*survival) (terminal : (alive:ℚ) ≤ penalty)
    (removed : reserve = old-alive) (mono : alive≤old) :
    demand-penalty ≤ reserve-(old:ℚ)*(1-survival) := by
  have h : (reserve:ℚ)=(old:ℚ)-(alive:ℚ) := by rw [removed,Nat.cast_sub mono]
  linarith only [h,initial,terminal]

def factor (steps : List (ℚ × ℚ)) := (steps.map Prod.fst).prod

def stock (u : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => u
  | (_,h)::tail => stock (u-h) tail

def weightedExcess (u : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (v,h)::tail => (h-(1-v)*u)*factor tail + weightedExcess (u-h) tail

theorem telescopes (u : ℚ) (steps : List (ℚ × ℚ)) :
    weightedExcess u steps = u*factor steps-stock u steps := by
  induction steps generalizing u with
  | nil => simp [weightedExcess,factor,stock]
  | cons step tail ih =>
    obtain ⟨v,h⟩ := step
    simp only [weightedExcess,stock,ih,factor,List.map_cons,List.prod_cons]
    ring

/-- The same middle assignment excludes every adaptive choice of both ends
when its global stock and all terminal progression capacities meet the
given thresholds. The survivors below are actual integer sites. -/
theorem both_ends {ι β : Type*} [DecidableEq β]
    (early : Finset ι) (badStock : ι → Finset β) (badRows : Finset β)
    (m : β) (good : m ∉ badRows ∪ early.biUnion badStock)
    (P : Finset ℕ) (S : ι → β → Finset ℕ) (K : ℕ) (cap : ℕ → ℕ)
    (floorBound : ∀ e ∈ early, m ∉ badStock e → K≤(S e m).card)
    (rowBound : m ∉ badRows → ∀ e ∈ early, ∀ p ∈ P, ∀ r : ℕ,
      ((S e m).filter fun n => n%p=r%p).card ≤ cap p)
    (e : ι) (he : e∈early) (a : ℕ → ℕ) :
    K ≤ ((S e m).filter (fun n => ∀ p ∈ P, n%p≠a p%p)).card + ∑ p ∈ P, cap p := by
  classical
  let live := (S e m).filter fun n => ∀ p ∈ P, n%p≠a p%p
  let row (p : ℕ) := (S e m).filter fun n => n%p=a p%p
  have g := not_or.mp (fun h => good (mem_union.mpr h))
  have low := floorBound e he (fun h => g.2 (mem_biUnion.mpr ⟨e,he,h⟩))
  have sub : S e m ⊆ live ∪ P.biUnion row := by
    intro n hn
    by_cases h : ∀ p ∈ P, n%p≠a p%p
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · push_neg at h
      obtain ⟨p,hp,hit⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hit⟩⟩)
  have upper : (P.biUnion row).card ≤ ∑ p ∈ P, cap p :=
    card_biUnion_le.trans (sum_le_sum fun p hp => rowBound g.1 e he p hp (a p))
  exact low.trans ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left upper _)))

end ExclusionBlocCentral687
#print axioms ExclusionBlocCentral687.all_early
#print axioms ExclusionBlocCentral687.deficit
#print axioms ExclusionBlocCentral687.telescopes
#print axioms ExclusionBlocCentral687.both_ends
