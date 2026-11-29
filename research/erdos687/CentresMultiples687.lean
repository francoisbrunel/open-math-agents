import TranslationsProtegees687

namespace CentresMultiples687
open Finset

/-- Erasing every row through any chosen center can expose at most
the sum of charges, even when rows were the only alternative covers. -/
theorem choose_centers {k : ℕ} (U P : Finset ℕ) (A : ℕ → Finset ℕ)
    (S : Fin k → Finset ℕ) (e : Fin k → ℕ)
    (full : ∀ n ∈ U, ∃ p ∈ P, n ∈ A p)
    (energy : ∀ i, (∑ p ∈ P, ((S i).filter fun c => c ∈ A p).card*(U ∩ A p).card)
      < (S i).card*(e i+1)) :
    ∃ c : Fin k → ℕ, (∀ i, c i ∈ S i) ∧
      (U.filter fun n => ∀ p ∈ P, n ∈ A p → ∃ i, c i ∈ A p).card ≤ ∑ i, e i := by
  classical
  have pick (i : Fin k) := TranslationsProtegees687.exists_shift (S i) P
    (fun c p => c ∈ A p) (fun p => (U ∩ A p).card) (e i) (energy i)
  choose c inside cheap using pick
  let rows (i : Fin k) := P.filter fun p => c i ∈ A p
  let loss (i : Fin k) := (rows i).biUnion fun p => U ∩ A p
  refine ⟨c,inside,?_⟩
  have sub : (U.filter fun n => ∀ p ∈ P, n ∈ A p → ∃ i, c i ∈ A p)
      ⊆ univ.biUnion loss := by
    intro n hn
    obtain ⟨hu,all⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hit⟩ := full n hu
    obtain ⟨i,hc⟩ := all p hp hit
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,hc⟩,mem_inter.mpr ⟨hu,hit⟩⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply (card_biUnion_le (s := rows i) (t := fun p => U ∩ A p)).trans
  simpa only [rows,sum_filter] using cheap i

end CentresMultiples687
#print axioms CentresMultiples687.choose_centers
