import CribleProtege687
import TranslationsProtegees687

namespace CentrePerce687
open Finset

/-- Sites surviving the early rows when the later rows that meet c
are erased. U already consists of early survivors. -/
def exposed (U P : Finset ℕ) (A : ℕ → Finset ℕ) (c : ℕ) :=
  U.filter fun n => ∀ p ∈ P, c ∉ A p → n ∉ A p

theorem charge (U P : Finset ℕ) (A : ℕ → Finset ℕ) (c : ℕ)
    (full : ∀ n ∈ U, ∃ p ∈ P, n ∈ A p) :
    (exposed U P A c).card ≤
      ∑ p ∈ P, if c∈A p then (U ∩ A p).card else 0 := by
  let rows := P.filter fun p => c ∈ A p
  have sub : exposed U P A c ⊆ rows.biUnion (fun p => U ∩ A p) := by
    intro n hn
    obtain ⟨hu, remaining⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hit⟩ := full n hu
    have erased : c ∈ A p := by
      by_contra h
      exact remaining p hp h hit
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,erased⟩,mem_inter.mpr ⟨hu,hit⟩⟩
  have result := (card_le_card sub).trans card_biUnion_le
  simpa only [rows,sum_filter] using result

/-- The product of the two row populations controls a center in
the candidate stock S. No independence between populations is used. -/
theorem center (S U P : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ)
    (full : ∀ n ∈ U, ∃ p ∈ P, n ∈ A p)
    (energy : (∑ p ∈ P, (S ∩ A p).card * (U ∩ A p).card) < S.card*(e+1)) :
    ∃ c ∈ S, (exposed U P A c).card ≤ e := by
  have eqn (p : ℕ) : S.filter (fun c => c ∈ A p) = S ∩ A p := by ext n; simp
  obtain ⟨c,hc,small⟩ := TranslationsProtegees687.exists_shift S P
    (fun c p => c ∈ A p) (fun p => (U ∩ A p).card) e (by simpa only [eqn] using energy)
  exact ⟨c,hc,(charge U P A c full).trans small⟩

end CentrePerce687

#print axioms CentrePerce687.charge
#print axioms CentrePerce687.center
