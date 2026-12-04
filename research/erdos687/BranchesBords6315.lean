import ChoixConditionnels687
import Mathlib.Data.Nat.Prime.Basic

namespace BranchesBords6315
open ChargePonderee687

abbrev Domain := ℕ → ℕ → Bool
def restrict (D : Domain) (p r : ℕ) (yes : Bool) : Domain := fun q u =>
  D q u && (q != p || ((u == r) == yes))
def Impossible (lo hi z anchor : ℕ) (D : Domain) := ∀ a : ℕ → ℕ,
  (∀ p ≤ z, p.Prime → a p%p=anchor%p) → (∀ p, D p (a p%p) = true) →
  ¬∀ n, lo≤n → n≤hi → ∃ p≤1583, p.Prime ∧ n%p=a p%p

theorem branch {lo hi z anchor : ℕ} (D : Domain) (p r : ℕ)
    (yes : Impossible lo hi z anchor (restrict D p r true))
    (no : Impossible lo hi z anchor (restrict D p r false)) : Impossible lo hi z anchor D := by
  intro a fixed legal
  by_cases h : a p % p = r
  · apply yes a fixed
    intro q
    simp only [restrict,legal q,Bool.true_and]
    by_cases eq : q=p <;> simp [eq,h]
  · apply no a fixed
    intro q
    simp only [restrict,legal q,Bool.true_and]
    by_cases eq : q=p <;> simp [eq,h]

def fits (D : Domain) (S : Table) (q : ℕ × ℕ) := decide (0<q.1 ∧ q.1≤2^11 ∧
  CapaciteTrie687.peak (CapaciteTrie687.histogram 11 q.1 (ChoixConditionnels687.keep D q.1 S)) ≤ q.2)

def labels := (List.range 1584).filter (fun p => decide p.Prime)

theorem leaf (lo hi z anchor : ℕ) (D : Domain) (S early late : Table)
    (split : labels.all (fun p => if p ≤ z then decide ((p,anchor%p) ∈ early)
        else decide (p ∈ late.map Prod.fst)) = true)
    (clear : S.all (fun v => decide (lo≤v.1 ∧ v.1≤hi) &&
      early.all (fun q => decide (v.1%q.1 ≠ q.2))) = true)
    (caps : late.all (fits D S) = true) (gap : total late < total S) :
    Impossible lo hi z anchor D := by
  intro a fixed legal cover
  apply ChoixConditionnels687.leaf S late a D 11 (fun q _ => legal q.1)
    (fun q hq => of_decide_eq_true (List.all_eq_true.mp caps q hq)) gap
  intro v hv
  obtain ⟨range,free⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear v hv)
  obtain ⟨left,right⟩ := of_decide_eq_true range
  obtain ⟨p,hp,prime,e⟩ := cover v.1 left right
  have listed : p∈labels := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true prime⟩
  have info := List.all_eq_true.mp split p listed
  by_cases small : p ≤ z
  · simp only [small,ite_true,decide_eq_true_eq] at info
    have miss := of_decide_eq_true (List.all_eq_true.mp free _ info)
    exact False.elim (miss (e.trans (fixed _ small prime)))
  · simp only [small,ite_false,decide_eq_true_eq,List.mem_map] at info
    obtain ⟨q,hq,eqn⟩ := info
    exact ⟨q,hq,by simpa only [eqn] using e⟩

end BranchesBords6315
#print axioms BranchesBords6315.leaf
#print axioms BranchesBords6315.branch
