import Plein1583_6315
import Retouches1583_6272
import CapaciteTrie687

namespace ObstructionBords6315
open ChargePonderee687 Retouches1583_6272

abbrev anchor := Plein1583_6315.At250.residue

def within (S : Table) (q : ℕ × ℕ) : Bool :=
  decide (0 < q.1 ∧ q.1 ≤ 2^11 ∧ CapaciteTrie687.peak (CapaciteTrie687.histogram 11 q.1 S) ≤ q.2)

theorem reject (lo hi z : ℕ) (S early late : Table)
    (split : pool.all (fun r => if r.p ≤ z then decide ((r.p,anchor%r.p) ∈ early)
        else decide (r.p ∈ late.map Prod.fst)) = true)
    (clear : S.all (fun v => decide (lo≤v.1 ∧ v.1≤hi) &&
      early.all (fun q => decide (v.1%q.1 ≠ q.2))) = true)
    (caps : late.all (within S) = true) (gap : total late < total S) (a : ℕ → ℕ)
    (fixed : ∀ p ≤ z, p.Prime → a p%p=anchor%p) :
    ¬∀ n ∈ Finset.Icc lo hi, ∃ p ∈ (1583:ℕ).primesLE, n%p=a p%p := by
  intro cover
  have hit (v : ℕ × ℕ) (hv : v∈S) : ∃ q ∈ late, v.1%q.1 = a q.1%q.1 := by
    obtain ⟨range,free⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear v hv)
    obtain ⟨p,hp,e⟩ := cover v.1 (Finset.mem_Icc.mpr (of_decide_eq_true range))
    obtain ⟨r,hr,rfl⟩ := liftPrime hp
    have info := List.all_eq_true.mp split r hr
    by_cases small : r.p ≤ z
    · simp only [small,if_true,decide_eq_true_eq] at info
      have no := of_decide_eq_true (List.all_eq_true.mp free _ info)
      exact False.elim (no (e.trans (fixed _ small (Nat.mem_primesLE.mp hp).2)))
    · simp only [small,if_false,decide_eq_true_eq,List.mem_map] at info
      obtain ⟨q,hq,eqn⟩ := info
      exact ⟨q,hq,by simpa only [eqn] using e⟩
  have upper := capacity S late a (fun q hq v _ => by
    obtain ⟨hp,bound,ok⟩ := of_decide_eq_true (List.all_eq_true.mp caps q hq)
    exact CapaciteTrie687.row_bound 11 q.1 q.2 S hp bound ok v)
  exact gap.not_ge ((covered_weight S late a hit).trans upper)

end ObstructionBords6315
#print axioms ObstructionBords6315.reject
