import MargesPaires687

namespace MasquesTronques687
open Finset MargesPaires687

def above (P A : Finset ℕ) := P.powerset.filter fun B => A ⊂ B
def target (u : ℕ → ℚ) (k : ℕ) (A : Finset ℕ) : ℚ :=
  if A.card≤k then ∏ p ∈ A, u p else 0

/-- Downward inversion of the truncated independent moments. -/
def atom (P : Finset ℕ) (u : ℕ → ℚ) (k : ℕ) (A : Finset ℕ) : ℚ :=
  target u k A - ∑ B : above P A, atom P u k B.val
termination_by P.card - A.card
decreasing_by
  have h := mem_filter.mp B.property
  have larger := card_lt_card h.2
  have top := card_le_card (mem_powerset.mp h.1)
  omega

theorem mass_eq (P A : Finset ℕ) (u : ℕ → ℚ) (k : ℕ) :
    atom P u k A = target u k A - ∑ B ∈ above P A, atom P u k B := by
  rw [atom]
  simp only [sum_coe_sort]

theorem exact_moment (P A : Finset ℕ) (u : ℕ → ℚ) (k : ℕ) (h : A ⊆ P) :
    moment P A (atom P u k) = target u k A := by
  have split : (P.powerset.filter fun B => A⊆B)=insert A (above P A) := by
    ext B
    simp only [mem_filter,mem_powerset,mem_insert,above]
    by_cases eq : B=A
    · simp [eq,h]
    · constructor
      · rintro ⟨sub,inc⟩
        exact Or.inr ⟨sub,Finset.ssubset_iff_subset_ne.mpr ⟨inc,Ne.symm eq⟩⟩
      · rintro (e | ⟨sub,inc⟩)
        · exact (eq e).elim
        · exact ⟨sub,inc.le⟩
  have out : A∉above P A := by simp [above]
  rw [moment,split,sum_insert out,mass_eq]
  ring

theorem bounds (P : Finset ℕ) (u : ℕ → ℚ) (k : ℕ)
    (pos : ∀ p ∈ P, 0 ≤ u p) (small : (∑ p ∈ P, u p)≤1)
    (A : Finset ℕ) (sub : A⊆P) :
    (1-(∑ p ∈ P, u p))*target u k A ≤ atom P u k A ∧
    atom P u k A ≤ target u k A := by
  classical
  generalize dist : P.card-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    let m := atom P u k
    have non (B : Finset ℕ) (hB : B ∈ above P A) : 0≤m B := by
      obtain ⟨inP,more⟩ := mem_filter.mp hB
      have bsub := mem_powerset.mp inP
      have size := card_lt_card more
      have top := card_le_card bsub
      have earlier := ih (P.card-B.card) (by omega) B bsub rfl
      have good : 0≤target u k B := by
        unfold target
        split_ifs
        · exact prod_nonneg fun p hp => pos p (bsub hp)
        · rfl
      exact (mul_nonneg (sub_nonneg.mpr small) good).trans earlier.1
    have charge (p : ℕ) (hp : p ∈ P \ A) :
        moment P (insert p A) m = ∑ B ∈ above P A, if p∈B then m B else 0 := by
      rw [←sum_filter]
      unfold moment
      congr 1
      ext B
      simp only [mem_filter,above,insert_subset_iff,mem_powerset]
      constructor
      · rintro ⟨bP,pB,aB⟩
        refine ⟨⟨bP,Finset.ssubset_iff_subset_ne.mpr ⟨aB,?_⟩⟩,pB⟩
        rintro rfl
        exact (mem_sdiff.mp hp).2 pB
      · rintro ⟨⟨bP,aB⟩,pB⟩
        exact ⟨bP,pB,aB.le⟩
    have account : (∑ B ∈ above P A, m B) ≤
        ∑ p ∈ P \ A, moment P (insert p A) m := by
      rw [sum_congr rfl charge,sum_comm]
      apply sum_le_sum
      intro B hB
      obtain ⟨bP,more⟩ := mem_filter.mp hB
      obtain ⟨p,pB,pA⟩ := not_subset.mp more.not_ge
      have present : p∈P \ A := mem_sdiff.mpr ⟨mem_powerset.mp bP pB,pA⟩
      simpa [pB] using (single_le_sum (f:=fun i => if i∈B then m B else 0)
        (fun i _ => by split <;> first | exact non B hB | rfl) present)
    have each (p : ℕ) (hp : p∈P \ A) :
        moment P (insert p A) m ≤ target u k A*u p := by
      obtain ⟨pP,pA⟩ := mem_sdiff.mp hp
      rw [show m=atom P u k from rfl,exact_moment _ _ _ _ (insert_subset pP sub)]
      simp only [target,card_insert_of_notMem pA,prod_insert pA]
      have nn : 0 ≤ (∏ q ∈ A, u q)*u p :=
        mul_nonneg (prod_nonneg fun q hq => pos q (sub hq)) (pos p pP)
      by_cases succ : A.card+1≤k
      · have base : A.card≤k := by omega
        simp [succ,base,mul_comm]
      · by_cases base : A.card≤k <;> simp [succ,base,nn]
    have tnon : 0≤target u k A := by
      unfold target
      split_ifs
      · exact prod_nonneg fun p hp => pos p (sub hp)
      · rfl
    have total := (account.trans (sum_le_sum each)).trans_eq (mul_sum ..).symm
    have before : (∑ p ∈ P \ A, u p)≤∑ p ∈ P, u p :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ => pos p hp
    have upper := total.trans (mul_le_mul_of_nonneg_left before tnon)
    have zero := sum_nonneg (s:=above P A) (f:=m) non
    rw [mass_eq]
    change _ ≤ target u k A - ∑ B ∈ above P A, m B ∧ target u k A - ∑ B ∈ above P A, m B ≤ _
    constructor <;> linarith only [upper,zero]

end MasquesTronques687
#print axioms MasquesTronques687.exact_moment
#print axioms MasquesTronques687.bounds
