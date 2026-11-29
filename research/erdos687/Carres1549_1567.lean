import BudgetPaires687
import StockTriangles687
namespace Carres1549_1567
open Finset ComposantesTardives687
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
def sites : Finset ℕ := {199,9493,9517,18811,127,9481,9529,18883}
def labels : Finset ℕ := {1549,1553,1559,1567}
def pairs : Finset (ℕ×ℕ) := {(1549,1553),(1559,1567)}
def a : ℕ → ℕ
  | 1549 => 199
  | 1553 => 199
  | 1559 => 127
  | 1567 => 127
  | _ => 0
def b : ℕ → ℕ
  | 1549 => 223
  | 1553 => 175
  | 1559 => 175
  | 1567 => 79
  | _ => 0
theorem fractional : ∀ n∈sites, (∑ p∈labels, ((if n%p=a p then 1 else 0)+
    (if n%p=b p then 1 else 0)))=(2:ℕ) := by decide +kernel
theorem integer_bound (f : ℕ → ℕ) :
    (labels.biUnion fun p => row sites p (f p)).card≤6 := by
  have covered : labels ⊆ pairs.biUnion (fun d => {d.1,d.2}) := by decide +kernel
  have sub : labels.biUnion (fun p => row sites p (f p)) ⊆
      pairs.biUnion (fun d => row sites d.1 (f d.1) ∪ row sites d.2 (f d.2)) := by
    intro n hn
    obtain ⟨p,hp,hit⟩ := mem_biUnion.mp hn
    obtain ⟨d,hd,choice⟩ := mem_biUnion.mp (covered hp)
    apply mem_biUnion.mpr
    refine ⟨d,hd,?_⟩
    rcases (show p=d.1 ∨ p=d.2 by simpa using choice) with rfl|rfl
    · exact mem_union_left _ hit
    · exact mem_union_right _ hit
  have h := BudgetPaires687.total pairs sites (by decide +kernel) (fun _ => 3) (by decide +kernel) f
  exact ((card_le_card sub).trans h).trans (by decide +kernel : (∑ _d∈pairs,3)≤6)
theorem attained : (labels.biUnion fun p => row sites p (a p)).card=6 := by decide +kernel
theorem admissible : ∀ p : ℕ, p.Prime → ∃ r<p, ∀ n∈sites, n%p≠r := by
  apply StockTriangles687.admissible (K:=8) (by decide +kernel)
  exact of_decide_eq_true (by decide +kernel)
theorem consecutive : (Icc 1549 1567).filter Nat.Prime=labels := by decide +kernel
end Carres1549_1567
#print axioms Carres1549_1567.fractional
#print axioms Carres1549_1567.integer_bound
#print axioms Carres1549_1567.attained
#print axioms Carres1549_1567.admissible
#print axioms Carres1549_1567.consecutive
