import BaseDeResidus687
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace TestsPlans687
open Finset

abbrev Index (k : ℕ) := (d : Fin (k+1)) × Fin (d.val+1)
abbrev Line := ℚ × ℚ × ℚ

def coordinates (k : ℕ) (u v : ℕ → ℚ) (n : ℕ) (t : Index k) : ℚ :=
  (u n)^(t.1.val-t.2.val) * (v n)^t.2.val

def value (l : Line) (u v : ℚ) : ℚ := l.1*u+l.2.1*v+l.2.2

private theorem product_form (k : ℕ) (u v : ℕ → ℚ) (rows : List Line) (i j : ℕ)
    (fits : i+j+rows.length ≤ k) :
    ∃ L : (Index k → ℚ) →ₗ[ℚ] ℚ, ∀ n, L (coordinates k u v n) =
      (u n)^i * (v n)^j * (rows.map fun l => value l (u n) (v n)).prod := by
  induction rows generalizing i j with
  | nil =>
    let t : Index k := ⟨⟨i+j,by simp at fits; omega⟩,⟨j,by change j < i+j+1; omega⟩⟩
    refine ⟨LinearMap.proj t,?_⟩
    intro n
    simp [coordinates,t]
  | cons l rest ih =>
    simp only [List.length_cons] at fits
    obtain ⟨A,hA⟩ := ih (i+1) j (by omega)
    obtain ⟨B,hB⟩ := ih i (j+1) (by omega)
    obtain ⟨C,hC⟩ := ih i j (by omega)
    refine ⟨l.1 • A+l.2.1 • B+l.2.2 • C,?_⟩
    intro n
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hA,hB,hC,
      pow_succ,List.map_cons,List.prod_cons,value]
    ring

theorem count_indices (k : ℕ) : Fintype.card (Index k) = (k+2).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ d : Fin (k+1), (fun i : ℕ => i+1) d.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => d+1) (k+1)]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    simp [Nat.choose_succ_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- A single set of at most (k+2 choose 2) actual sites tests every
cover by k planar lines. The lines can come from any prescribed pool. -/
theorem lines_core (k : ℕ) (S : Finset ℕ) (u v : ℕ → ℚ) :
    ∃ T ⊆ S, T.card ≤ (k+2).choose 2 ∧ ∀ rows : List Line, rows.length ≤ k →
      (∀ n ∈ T, ∃ l ∈ rows, value l (u n) (v n) = 0) →
      ∀ n ∈ S, ∃ l ∈ rows, value l (u n) (v n) = 0 := by
  obtain ⟨T,sub,sz,test⟩ := BaseDeResidus687.linear_tests S (coordinates k u v)
  refine ⟨T,sub,sz.trans (count_indices k).le,?_⟩
  intro rows len h n hn
  obtain ⟨L,eval⟩ := product_form k u v rows 0 0 (by simpa using len)
  have equiv (m : ℕ) : L (coordinates k u v m) = 0 ↔
      ∃ l ∈ rows, value l (u m) (v m) = 0 := by simp [eval,List.prod_eq_zero_iff]
  exact (equiv n).mp (test L (fun m hm => (equiv m).mpr (h m hm)) n hn)

end TestsPlans687
#print axioms TestsPlans687.count_indices
#print axioms TestsPlans687.lines_core
