import Mathlib.Tactic

namespace ExtremumsMotifs687

/-- Exchanging a chosen prime for an earlier unused one in the
two-site problem increases the numerator by their difference. -/
theorem swap_gain {l p : ℕ} (atleast : 2≤l) (order : l≤p) :
    (l-1)*(p-2) = (l-2)*(p-1)+(p-l) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le atleast
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le order
  subst p
  subst l
  have a : 2+u-1 = u+1 := by omega
  have b : 2+u+v-2 = u+v := by omega
  have c : 2+u+v-1 = u+v+1 := by omega
  have d : 2+u+v-(2+u) = v := by omega
  have e : 2+u-2 = u := by omega
  rw [a,b,c,d,e]
  ring

/-- Number of allowed prefix assignments for translates of a normalized
triple, using precisely the primes 2, 3 and 5. -/
def count3 (u v : ℕ) := (([2,3,5] : List ℕ).map
  (fun p => p-([0,u%p,v%p] : List ℕ).dedup.length)).prod

theorem maximum_on_triples :
    (∀ u ∈ List.range 31, ∀ v ∈ List.range 31, 0<u → u<v → count3 u v ≤ 6)
      ∧ count3 6 30 = 6 := by decide +kernel

theorem maximum_on_progressions :
    (∀ d ∈ List.range 16, 0<d → count3 d (2*d) ≤ 4) ∧ count3 6 12 = 4 := by
  decide +kernel

end ExtremumsMotifs687
#print axioms ExtremumsMotifs687.swap_gain
#print axioms ExtremumsMotifs687.maximum_on_triples
#print axioms ExtremumsMotifs687.maximum_on_progressions
