import Mathlib.Tactic

namespace CompressionPaquets687
open Finset

/-- Extract exactly j rows from integer loads with total at least bN+e. -/
theorem extract (P : Finset ℕ) (w : ℕ → ℕ) (b e j : ℕ)
    (room : j ≤ P.card) (mass : b*P.card+e ≤ ∑ p ∈ P, w p) :
    ∃ A ⊆ P, A.card=j ∧ b*j+min e j ≤ ∑ p ∈ A, w p := by
  classical
  let heavy := P.filter fun p => b < w p
  by_cases many : j ≤ heavy.card
  · obtain ⟨A,sub,size⟩ := exists_subset_card_eq many
    refine ⟨A,sub.trans (filter_subset _ _),size,?_⟩
    have bound := sum_le_sum (s:=A) (f:=fun _ => b+1) (g:=w)
      (fun p hp => (mem_filter.mp (sub hp)).2)
    simp only [sum_const,smul_eq_mul,size] at bound
    have := Nat.min_le_right e j
    nlinarith
  · obtain ⟨A,inA,sub,size⟩ := exists_subsuperset_card_eq (filter_subset _ _ : heavy ⊆ P)
      (by omega : heavy.card ≤ j) room
    refine ⟨A,sub,size,?_⟩
    have bound := sum_le_sum (s:=P \ A) (f:=w) (g:=fun _ => b) (by
      intro p hp
      have h := mem_sdiff.mp hp
      by_contra! high
      exact h.2 (inA (mem_filter.mpr ⟨h.1,high⟩)))
    rw [sum_const,smul_eq_mul] at bound
    have sizes := card_sdiff_add_card_eq_card sub
    have total := sum_sdiff sub (f:=w)
    have split := congrArg (fun v : ℕ => b*v) sizes
    rw [Nat.mul_add] at split
    have := Nat.min_le_left e j
    rw [size] at split
    nlinarith only [bound,total,split,mass,this]

def captured (S P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => ∃ p ∈ P, n%p=a p%p

/-- Preserve b sites per retained row and up to one surplus per retained
row. Sites with several hits are assigned once before selecting rows. -/
theorem compress (S P : Finset ℕ) (a : ℕ → ℕ) (b e j : ℕ) (room : j ≤ P.card)
    (mass : b*P.card+e ≤ (captured S P a).card) :
    ∃ A ⊆ P, A.card=j ∧ b*j+min e j ≤ (captured S A a).card := by
  classical
  let T := captured S P a
  let f (n : ℕ) := if h : ∃ p ∈ P, n%p=a p%p then h.choose else 0
  have owns (n : ℕ) (hn : n ∈ T) : f n ∈ P ∧ n%(f n)=a (f n)%(f n) := by
    have ex := (mem_filter.mp hn).2
    simpa only [f,dif_pos ex] using ex.choose_spec
  let w (p : ℕ) := (T.filter fun n => f n=p).card
  have full : ∑ p ∈ P, w p = T.card := by
    rw [show (∑ p ∈ P, w p) = (T.filter (fun n => f n ∈ P)).card from
      sum_card_fiberwise_eq_card_filter T P f]
    rw [filter_eq_self.mpr (fun n hn => (owns n hn).1)]
  obtain ⟨A,sub,size,weight⟩ := extract P w b e j room (by rwa [full])
  refine ⟨A,sub,size,weight.trans ?_⟩
  change (∑ p ∈ A, (T.filter fun n => f n=p).card) ≤ _
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro n hn
  obtain ⟨hT,hA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨(mem_filter.mp hT).1, f n,hA,(owns n hT).2⟩

end CompressionPaquets687
#print axioms CompressionPaquets687.extract
#print axioms CompressionPaquets687.compress
