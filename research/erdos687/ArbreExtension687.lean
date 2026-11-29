import ChoixConditionnels687
import MelangeExtension130

namespace ArbreExtension687
open ChargePonderee687
abbrev Domain := ℕ → ℕ → Bool
def tailLabels := MelangeExtension130.masses.map Prod.fst
def legal (P : Domain) (a : ℕ → ℕ) := ∀ q, P q (a q%q) = true
def restrict (P : Domain) (p r : ℕ) (yes : Bool) : Domain := fun q u =>
  P q u && (q != p || ((u == r) == yes))
def covers (a : ℕ → ℕ) := ∀ n ∈ Finset.Icc 1 5262,
  ∃ p ∈ Nat.primesLE 1223, n ≡ a p [MOD p]
def fixed (a : ℕ → ℕ) := ∀ q ∈ MelangeExtension130.earlyRows, a q.1 % q.1 = q.2
def impossible (P : Domain) := ∀ a, fixed a → legal P a → ¬ covers a

theorem branch (P : Domain) (p r : ℕ)
    (first : impossible (restrict P p r true)) (second : impossible (restrict P p r false)) :
    impossible P := by
  intro a fixed' good
  by_cases h : a p % p = r
  · apply first a fixed'
    intro q
    simp only [restrict,good q,Bool.true_and]
    by_cases eq : q=p <;> simp [eq,h]
  · apply second a fixed'
    intro q
    simp only [restrict,good q,Bool.true_and]
    by_cases eq : q=p <;> simp [eq,h]

def fits (P : Domain) (L : Table) (q : ℕ × ℕ) := decide (0<q.1 ∧ q.1≤2^11 ∧
  CapaciteTrie687.peak (CapaciteTrie687.histogram 11 q.1 (ChoixConditionnels687.keep P q.1 L)) ≤ q.2)

def clear (n : ℕ) := decide (1≤n ∧ n≤5262) &&
  !(MelangeExtension130.earlyRows.any (Partition5247.hits n))

theorem leaf (P : Domain) (L T : Table)
    (caps : T.all (fits P L) = true) (short : total T < total L)
    (labels : T.map Prod.fst = tailLabels) (points : L.all (fun v => clear v.1) = true) :
    impossible P := by
  intro a fixed' good cover
  apply ChoixConditionnels687.leaf L T a P 11 (fun q _ => good q.1)
    (fun q hq => of_decide_eq_true (List.all_eq_true.mp caps q hq)) short
  intro v hv
  have cleared := Bool.and_eq_true_iff.mp (List.all_eq_true.mp points v hv)
  obtain ⟨p,hp,hit⟩ := cover v.1 (Finset.mem_Icc.mpr (of_decide_eq_true cleared.1))
  have member : p ∈ Enumeration1223.early ++ Enumeration1223.late := by
    by_cases small : p ∈ Nat.primesLE 617
    · exact List.mem_append_left _ (List.mem_toFinset.mp (by rwa [Enumeration1223.early_labels]))
    · exact List.mem_append_right _ (List.mem_toFinset.mp (by
        rw [Enumeration1223.late_labels]
        exact Finset.mem_sdiff.mpr ⟨hp,small⟩))
  rw [← MelangeExtension130.labels] at member
  rcases List.mem_append.mp member with early|late
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp early
    have eq : v.1 % q.1 = a q.1 % q.1 := hit
    have used : MelangeExtension130.earlyRows.any (Partition5247.hits v.1) = true :=
      List.any_eq_true.mpr ⟨q,hq,by simpa [Partition5247.hits] using eq.trans (fixed' q hq)⟩
    simp [used] at cleared
  · change p ∈ tailLabels at late
    rw [← labels] at late
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp late
    exact ⟨q,hq,hit⟩

end ArbreExtension687
#print axioms ArbreExtension687.branch
#print axioms ArbreExtension687.leaf
