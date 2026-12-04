import BranchesBords6315
import CapaciteChiffres687

namespace BordsPoidsBinaires6315
open BranchesBords6315 ChargePonderee687

def fits (D : Domain) (S : Table) (q : ℕ × ℕ) :=
  let kept := ChoixConditionnels687.keep D q.1 S
  decide (0<q.1 ∧ q.2<1048576 ∧ total kept<1048576) &&
    CapaciteChiffres687.check q.1 q.2 kept

def cleared (lo hi : ℕ) (early : Table) (n : ℕ) :=
  decide (lo≤n ∧ n≤hi) && early.all (fun q => decide (n%q.1 ≠ q.2))

theorem leaf (lo hi z anchor : ℕ) (D : Domain) (S early late : Table)
    (sites names : List ℕ)
    (split : labels.all (fun p => if p≤z then decide ((p,anchor%p)∈early)
        else decide (p∈names)) = true)
    (rows : late.map Prod.fst = names)
    (clear : sites.all (cleared lo hi early) = true)
    (support : S.all (fun v => decide (v.1∈sites)) = true)
    (caps : late.all (fits D S) = true) (gap : total late < total S) :
    Impossible lo hi z anchor D := by
  intro a fixed legal cover
  have hit (v : ℕ × ℕ) (hv : v∈S) : ∃ q∈late, v.1%q.1=a q.1%q.1 := by
    have hs := of_decide_eq_true (List.all_eq_true.mp support v hv)
    obtain ⟨range,free⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear _ hs)
    obtain ⟨left,right⟩ := of_decide_eq_true range
    obtain ⟨p,hp,prime,e⟩ := cover v.1 left right
    have listed : p∈labels := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true prime⟩
    have info := List.all_eq_true.mp split p listed
    by_cases small : p≤z
    · simp only [small,ite_true,decide_eq_true_eq] at info
      have miss := of_decide_eq_true (List.all_eq_true.mp free _ info)
      exact False.elim (miss (e.trans (fixed _ small prime)))
    · simp only [small,ite_false,decide_eq_true_eq,←rows,List.mem_map] at info
      obtain ⟨q,hq,eqn⟩ := info
      exact ⟨q,hq,by simpa only [eqn] using e⟩
  have upper (T : Table) (inT : ∀ q∈T, q∈late) : bill S a T ≤ total T := by
    induction T with
    | nil => rfl
    | cons q qs ih =>
      have hq := inT q (by simp)
      obtain ⟨data,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp caps q hq)
      obtain ⟨pos,cap,size⟩ := of_decide_eq_true data
      have bound := CapaciteChiffres687.bound q.1 q.2 _ pos cap size ok
        (a q.1%q.1) (Nat.mod_lt _ pos)
      rw [ChoixConditionnels687.same_load D S q.1 _ (legal q.1)] at bound
      exact Nat.add_le_add bound (ih (fun u hu => inT u (by simp [hu])))
  exact gap.not_ge ((covered_weight S late a hit).trans (upper late (fun _ h => h)))

end BordsPoidsBinaires6315
#print axioms BordsPoidsBinaires6315.leaf
