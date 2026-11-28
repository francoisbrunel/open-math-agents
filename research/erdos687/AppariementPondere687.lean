import Mathlib.Tactic

namespace AppariementPondere687
open Finset
noncomputable section

/-- Extract a disjoint family from weighted edges when the closed
neighborhood of each edge carries at most K units of weight. -/
theorem pack {ι : Type*} (E : Finset ι) (conf : ι → ι → Prop)
    [DecidableRel conf] (refl : ∀ e, conf e e) (sym : ∀ {e f}, conf e f → conf f e)
    (w : ι → ℝ) (K : ℝ) (pos : ∀ e ∈ E, 0 ≤ w e)
    (cap : ∀ e ∈ E, (∑ f ∈ E with conf e f, w f) ≤ K) :
    ∃ M ⊆ E, (M : Set ι).Pairwise (fun e f => ¬conf e f) ∧
      (∑ e ∈ E, w e) ≤ (M.card : ℝ)*K := by
  classical
  let good := E.powerset.filter fun (F : Finset ι) => (F : Set ι).Pairwise (fun e f => ¬conf e f)
  have empty : (∅ : Finset ι) ∈ good := by simp [good]
  obtain ⟨M,hm,maximal⟩ := good.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨hsub,sep⟩ := mem_filter.mp hm
  have sub := mem_powerset.mp hsub
  have neighbor (f : ι) (hf : f ∈ E) : ∃ e ∈ M, conf e f := by
    by_contra! avoid
    have absent : f ∉ M := fun h => avoid f h (refl f)
    have grow : insert f M ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf sub),?_⟩
      intro i hi j hj ne
      change i ∈ insert f M at hi
      change j ∈ insert f M at hj
      by_cases ieq : i=f
      · subst i
        have jm := (mem_insert.mp hj).resolve_left (Ne.symm ne)
        exact fun h => avoid j jm (sym h)
      · have im := (mem_insert.mp hi).resolve_left ieq
        by_cases jeq : j=f
        · subst j
          exact avoid i im
        · exact sep im ((mem_insert.mp hj).resolve_left jeq) ne
    have := maximal _ grow
    simp [card_insert_of_notMem absent] at this
  refine ⟨M,sub,sep,?_⟩
  calc
    _ ≤ ∑ f ∈ E, ∑ e ∈ M, if conf e f then w f else 0 := by
      apply sum_le_sum
      intro f hf
      obtain ⟨e,he,hit⟩ := neighbor f hf
      have h := single_le_sum (f := fun i => if conf i f then w f else 0)
        (fun i _ => by split <;> simp_all) he
      simpa [hit] using h
    _ = ∑ e ∈ M, ∑ f ∈ E with conf e f, w f := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _ ∈ M, K := sum_le_sum fun e he => cap e (sub he)
    _ = _ := by simp

/-- A prime and each of the two endpoints are separate resources.
Normalize prime mass to one and bound each endpoint load by B. -/
theorem pairs {ι : Type*} (E : Finset ι) (p l r : ι → ℕ) (w : ι → ℝ)
    (B : ℝ) (pos : ∀ e ∈ E, 0 ≤ w e)
    (color : ∀ e ∈ E, (∑ f ∈ E with p e = p f, w f) ≤ 1)
    (point : ∀ n, (∑ f ∈ E with n=l f ∨ n=r f, w f) ≤ B) :
    ∃ M ⊆ E, (M : Set ι).Pairwise (fun e f =>
      ¬(p e=p f ∨ (l e=l f ∨ l e=r f) ∨ (r e=l f ∨ r e=r f))) ∧
      (∑ e ∈ E, w e) ≤ (M.card : ℝ)*(1+2*B) := by
  classical
  refine pack E _ (fun _ => Or.inl rfl) ?_ w _ pos ?_
  · intro e f h
    rcases h with h|(h|h)|(h|h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl (Or.inr h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · intro e he
    have c := color e he
    have a := point (l e)
    have b := point (r e)
    simp only [sum_filter] at c a b ⊢
    have bound :
        (∑ f ∈ E, if p e=p f ∨ (l e=l f ∨ l e=r f) ∨ (r e=l f ∨ r e=r f) then w f else 0) ≤
        (∑ f ∈ E, if p e=p f then w f else 0) +
        (∑ f ∈ E, if l e=l f ∨ l e=r f then w f else 0) +
        (∑ f ∈ E, if r e=l f ∨ r e=r f then w f else 0) := by
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro f hf
      have nonneg := pos f hf
      by_cases h : p e=p f <;> by_cases a : l e=l f ∨ l e=r f <;>
        by_cases b : r e=l f ∨ r e=r f <;>
        simp [h,a,b] <;> linarith
    linarith

end
end AppariementPondere687
#print axioms AppariementPondere687.pack
#print axioms AppariementPondere687.pairs
