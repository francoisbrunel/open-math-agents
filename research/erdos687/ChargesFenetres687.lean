import Mathlib.Tactic

namespace ChargesFenetres687
open Finset

variable {ι : Type*} [Fintype ι]

def row (S : Finset ℕ) (p r : ℕ) := S.filter fun n => n%p=r%p
def missed (S P : Finset ℕ) (a : ℕ → ℕ) := S.filter fun n => ∀ p∈P,n%p≠a p%p

noncomputable def load (S : Finset ℕ) (p r : ℕ) : ℝ :=
  p * ((row S p r).card:ℝ) / S.card

theorem window (S P : Finset ℕ) (a : ℕ → ℕ) :
    S.card ≤ (missed S P a).card + ∑ p∈P,(row S p (a p)).card := by
  classical
  have sub : S⊆missed S P a ∪ P.biUnion (fun p => row S p (a p)) := by
    intro n hn
    by_cases hit : ∃ p∈P,n%p=a p%p
    · obtain ⟨p,hp,h⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,h⟩⟩)
    · push Not at hit
      exact mem_union_left _ (mem_filter.mpr ⟨hn,hit⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- The same chosen residue at each prime must carry the load in all
windows. The uncovered mass gives an explicit slack in this test. -/
theorem mass (S : ι → Finset ℕ) (P : Finset ℕ) (a : ℕ → ℕ)
    (pos : ∀ i, (S i).Nonempty) (pp : ∀ p∈P,0<p) :
    (Fintype.card ι:ℝ) ≤ (∑ i, ((missed (S i) P a).card:ℝ)/(S i).card) +
      ∑ p∈P, (∑ i,load (S i) p (a p))/(p:ℝ) := by
  classical
  have one (i : ι) : (1:ℝ) ≤ ((missed (S i) P a).card:ℝ)/(S i).card +
      ∑ p∈P, load (S i) p (a p)/(p:ℝ) := by
    have den : (0:ℝ)<(S i).card := by exact_mod_cast card_pos.mpr (pos i)
    have terms (p : ℕ) (hp : p∈P) : load (S i) p (a p)/(p:ℝ) =
        ((row (S i) p (a p)).card:ℝ)/(S i).card := by
      have nz : (p:ℝ)≠0 := by exact_mod_cast (pp p hp).ne'
      unfold load
      field_simp
    rw [sum_congr rfl terms,← sum_div,← add_div,le_div_iff₀ den,one_mul]
    exact_mod_cast window (S i) P a
  have summed := sum_le_sum (fun (i : ι) _ => one i) (s := univ)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib] at summed
  rw [sum_comm] at summed
  simpa only [sum_div] using summed

theorem uncovered (S : ι → Finset ℕ) (P : Finset ℕ) (a : ℕ → ℕ)
    (pos : ∀ i, (S i).Nonempty) (pp : ∀ p∈P,0<p) (b : ℝ)
    (cap : ∀ p∈P, (∑ i,load (S i) p (a p))≤b*(Fintype.card ι:ℝ)) :
    (Fintype.card ι:ℝ)*(1-b*∑ p∈P,(1:ℝ)/p) ≤
      ∑ i,((missed (S i) P a).card:ℝ)/(S i).card := by
  have h := mass S P a pos pp
  have bound := sum_le_sum (fun p hp => div_le_div_of_nonneg_right (cap p hp)
    (show (0:ℝ)≤p by positivity))
  have terms : (∑ p∈P,b*(Fintype.card ι:ℝ)/(p:ℝ)) =
      b*(Fintype.card ι:ℝ)*(∑ p∈P,(1:ℝ)/p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [terms] at bound
  linarith

end ChargesFenetres687
#print axioms ChargesFenetres687.mass
#print axioms ChargesFenetres687.uncovered
