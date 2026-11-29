import CapaciteTrie687

namespace ChoixConditionnels687
open ChargePonderee687

/- The Boolean predicate admits a set of residues for each label. It
need not be independent across applications of the branching theorem. -/
def keep (permit : ℕ → ℕ → Bool) (p : ℕ) (L : Table) :=
  L.filter fun v => permit p (v.1%p)

theorem same_load (permit : ℕ → ℕ → Bool) (L : Table) (p r : ℕ)
    (permitted : permit p r = true) : load p r (keep permit p L) = load p r L := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    by_cases ok : permit p (v.1%p) = true
    · simp [keep,List.filter_cons,ok,load] at ih ⊢
      rw [ih]
    · have ne : v.1%p ≠ r := fun h => ok (h ▸ permitted)
      simpa [keep,List.filter_cons,ok,load,ne] using ih

theorem leaf (L P : Table) (a : ℕ → ℕ) (permit : ℕ → ℕ → Bool) (d : ℕ)
    (legal : ∀ q ∈ P, permit q.1 (a q.1 % q.1) = true)
    (caps : ∀ q ∈ P, 0<q.1 ∧ q.1≤2^d ∧
      CapaciteTrie687.peak (CapaciteTrie687.histogram d q.1 (keep permit q.1 L)) ≤ q.2)
    (short : total P < total L) :
    ¬ ∀ v ∈ L, ∃ q ∈ P, v.1 % q.1 = a q.1 % q.1 := by
  intro cover
  have upper (T : Table) (sub : ∀ q ∈ T, q ∈ P) : bill L a T ≤ total T := by
    induction T with
    | nil => rfl
    | cons q qs ih =>
      have hq := sub q (by simp)
      obtain ⟨pos,size,cap⟩ := caps q hq
      have bound := CapaciteTrie687.row_bound d q.1 q.2 (keep permit q.1 L)
        pos size cap (a q.1,0)
      rw [same_load permit L q.1 _ (legal q hq)] at bound
      exact Nat.add_le_add bound (ih fun u hu => sub u (by simp [hu]))
  exact short.not_ge ((covered_weight L P a cover).trans (upper P fun _ h => h))

theorem split {Q : Prop} (p r : ℕ) (a : ℕ → ℕ)
    (chosen : a p % p = r → Q) (excluded : a p % p ≠ r → Q) : Q :=
  if h : a p % p = r then chosen h else excluded h

end ChoixConditionnels687
#print axioms ChoixConditionnels687.leaf
#print axioms ChoixConditionnels687.split
