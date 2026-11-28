import MotifCommun687

namespace EcartCommun687
open Finset MotifCommun687

def first (A : Finset ℕ) := if h : A.Nonempty then A.min' h else 0

def deltas (A : Finset ℕ) (L : ℕ) := (range L).filter fun d =>
  d ≠ 0 ∧ first A ∈ A ∧ first A+d ∈ A

theorem delta_count (A : Finset ℕ) {L : ℕ} (fits : A ⊆ range L) :
    A.card ≤ 1 + (deltas A L).card := by
  have low {x : ℕ} (hx : x ∈ A) : first A ≤ x := by
    simpa only [first,dif_pos (show A.Nonempty from ⟨x,hx⟩)] using min'_le A x hx
  have inj : A.card ≤ (insert 0 (deltas A L)).card := by
    apply card_le_card_of_injOn fun x => x-first A
    · intro x hx
      by_cases eq : x-first A=0
      · exact mem_insert.mpr (Or.inl eq)
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (fits hx))),
        eq,?_,?_⟩
      · simp only [first,dif_pos (show A.Nonempty from ⟨x,hx⟩)]
        exact min'_mem _ _
      · rwa [Nat.add_sub_of_le (low hx)]
    · intro x hx y hy eq
      have lx := low hx
      have ly := low hy
      dsimp at eq
      omega
  exact inj.trans ((card_insert_le _ _).trans (by omega))

theorem repeated_delta {ι : Type*} [DecidableEq ι] (C : Finset ι) (F : ι → Finset ℕ)
    {L t : ℕ} (fits : ∀ w ∈ C, F w ⊆ range L)
    (many : C.card + L*t < ∑ w ∈ C, (F w).card) :
    ∃ d ∈ range L, d ≠ 0 ∧ t < (C.filter fun w => d ∈ deltas (F w) L).card := by
  classical
  by_contra! bad
  have cap (d : ℕ) (hd : d ∈ range L) :
      (C.filter fun w => d ∈ deltas (F w) L).card ≤ t := by
    by_cases h : d=0
    · subst d
      simp [deltas]
    · exact bad d hd h
  have bound : (∑ w ∈ C, (F w).card) ≤ C.card+L*t := calc
    _ ≤ ∑ w ∈ C, (1+(deltas (F w) L).card) := sum_le_sum fun w hw => delta_count _ (fits w hw)
    _ = C.card + ∑ d ∈ range L, (C.filter fun w => d ∈ deltas (F w) L).card := by
      rw [sum_add_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
      simp only [deltas,Finset.card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      simp [hd]
    _ ≤ C.card + ∑ _d ∈ range L, t := Nat.add_le_add_left (sum_le_sum cap) _
    _ = _ := by simp
  exact many.not_ge bound

/-- One positive normalized difference recurs in distinct cells with
both endpoints carrying the same designated owner. -/
theorem owned_pairs (S P : Finset ℕ) (a owner : ℕ → ℕ) {H L t : ℕ} (hL : 0 < L)
    (inside : ∀ n ∈ S, n ≤ H)
    (owns : ∀ {n}, n ∈ S → owner n ∈ P ∧ n%(owner n)=a (owner n)%(owner n))
    (mass : (∑ p ∈ P, (H/p/L+1))+L*t < S.card) :
    ∃ d ∈ range L, d ≠ 0 ∧ t < ((cells P H L).filter fun w =>
      d ∈ deltas (owned_offsets S a owner L w) L).card :=
  repeated_delta _ _ (fun w _ => filter_subset _ _)
    ((Nat.add_le_add_right (cell_count P H L) _).trans_lt
      (mass.trans_le (cell_mass S P a owner hL inside owns)))

end EcartCommun687
#print axioms EcartCommun687.repeated_delta
#print axioms EcartCommun687.owned_pairs
