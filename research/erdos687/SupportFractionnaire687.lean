import HallCellules687

namespace SupportFractionnaire687
open Finset ReparationCellules687 HallCellules687

/-- Any feasible set of m constraints can be made fractionally feasible
by changing at most m label distributions in any given legal profile. -/
theorem localize (P T : Finset ℕ) (D : ℕ → Finset ℕ) (base : ℕ → ℕ → ℚ)
    (valid : Legal P D base) (feasible : Fractional P D T) :
    ∃ K ⊆ P, K.card ≤ T.card ∧ ∃ v, Legal P D v ∧
      (∀ p ∈ P, p ∉ K → v p = base p) ∧ ∀ n ∈ T, 1 ≤ score P v n := by
  classical
  obtain ⟨w,legal,hit⟩ := feasible
  obtain ⟨A,sub,best,hall⟩ := decomposition P T D
  let C := pool P D A
  have cardC : C.card ≤ A.card := by
    have h := best ∅ (empty_subset _)
    simp [pool] at h
    change (pool P D A).card ≤ A.card
    simpa [pool] using h
  obtain ⟨f,inj,choice⟩ := matching P T A D hall
  let R := T \ A
  let F := R.attach.image f
  let K := C ∪ F
  have inF (p : ℕ) : p∈F ↔ ∃ n, f n=p := by
    simp only [F,mem_image,mem_attach,true_and]
  have spec (r : ↥R) : f r ∉ C := (mem_sdiff.mp (choice r)).2
  have inP : K ⊆ P := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨n,_,ok⟩ := mem_biUnion.mp h
      exact (mem_filter.mp ok).1
    · obtain ⟨r,rfl⟩ := (inF p).mp h
      exact (mem_filter.mp (mem_sdiff.mp (choice r)).1).1
  have size : K.card ≤ T.card := by
    have z : F.card ≤ R.card := by simpa [F] using (card_image_le (s:=R.attach) (f:=f))
    have h := card_union_le C F
    have q : R.card = T.card-A.card := card_sdiff_of_subset sub
    have le := card_le_card sub
    dsimp only [K]
    omega
  let v (p r : ℕ) : ℚ := if p ∈ C then w p r else
    if h : ∃ n, f n=p then (if r=(Classical.choose h).val%p then 1 else 0) else base p r
  have matched (n : ↥R) (r : ℕ) : v (f n) r = (if r=n.val%f n then 1 else 0) := by
    have h : ∃ j, f j=f n := ⟨n,rfl⟩
    simp only [v,if_neg (spec n),dif_pos h,inj (Classical.choose_spec h)]
  have same (p : ℕ) (hp : p∉K) : v p = base p := by
    have left : p∉C := fun h => hp (mem_union_left _ h)
    have right : ¬∃ n, f n=p := fun h => hp (mem_union_right _ ((inF p).mpr h))
    funext r
    simp only [v,if_neg left,dif_neg right]
  have normalized : Legal P D v := by
    constructor
    · intro p hp r
      by_cases hc : p∈C
      · simpa only [v,if_pos hc] using legal.1 p hp r
      by_cases hf : p∈F
      · obtain ⟨n,rfl⟩ := (inF p).mp hf
        have ok := (mem_filter.mp (mem_sdiff.mp (choice n)).1).2
        rw [matched]
        by_cases hr : r=n.val%f n <;> simp_all
      · rw [same p (fun h => (mem_union.mp h).elim hc hf)]
        exact valid.1 p hp r
    · intro p hp
      by_cases hc : p∈C
      · simpa only [v,if_pos hc] using legal.2 p hp
      by_cases hf : p∈F
      · obtain ⟨n,rfl⟩ := (inF p).mp hf
        simp [matched,(mem_filter.mp (mem_sdiff.mp (choice n)).1).2]
      · rw [same p (fun h => (mem_union.mp h).elim hc hf)]
        exact valid.2 p hp
  refine ⟨K,inP,size,v,normalized,fun p _ => same p,?_⟩
  intro n hn
  by_cases ha : n∈A
  · apply (hit n hn).trans (sum_le_sum ?_)
    intro p hp
    by_cases hc : p∈C
    · simp [v,hc]
    · have absent : n%p ∉ D p := fun allow => hc (mem_biUnion.mpr
        ⟨n,ha,mem_filter.mpr ⟨hp,allow⟩⟩)
      rw [(legal.1 p hp _).2.2 absent]
      exact (normalized.1 p hp _).1
  · let r : ↥R := ⟨n,mem_sdiff.mpr ⟨hn,ha⟩⟩
    have one : v (f r) (n%f r) = 1 := by rw [matched]; simp [r]
    have hp := (mem_filter.mp (mem_sdiff.mp (choice r)).1).1
    exact one ▸ single_le_sum (f:=fun p => v p (n%p)) (fun p h => (normalized.1 p h _).1) hp

theorem many_low (P S : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℚ) (k : ℕ)
    (valid : Legal P D w) (infeasible : ¬ Fractional P D S)
    (small : ∀ T ⊆ S, T.card < k → Fractional P D T) :
    k ≤ (S.filter fun n => score P w n < (k:ℚ)).card := by
  classical
  by_contra! few
  let T := S.filter fun n => score P w n < (k:ℚ)
  obtain ⟨K,sub,size,v,legal,same,cover⟩ := localize P T D w valid (small T (filter_subset ..) few)
  apply infeasible
  refine ⟨v,legal,?_⟩
  intro n hn
  by_cases ht : n∈T
  · exact cover n ht
  · have high : (k:ℚ) ≤ score P w n := le_of_not_gt (fun low => ht (mem_filter.mpr ⟨hn,low⟩))
    have cost := loss P K D w v valid legal sub same n
    have count : K.card+1 ≤ k := Nat.lt_of_le_of_lt size few
    have count' : (K.card:ℚ)+1 ≤ k := by exact_mod_cast count
    linarith

end SupportFractionnaire687
#print axioms SupportFractionnaire687.localize
#print axioms SupportFractionnaire687.many_low
