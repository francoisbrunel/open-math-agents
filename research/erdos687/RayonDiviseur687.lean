import RayonUnite687
import TemoinIntervalle687

namespace RayonDiviseur687
open Finset TemoinIntervalle687

def guard (x a c : ℕ) : Bool :=
  (List.range' 2 (x-1)).all fun p => decide (c%p≠a%p)

theorem from_slices {x a r : ℕ} (safe : guard x a (r+1)=true)
    (left : Slice x a 1 (r+1)) (right : Slice x a (r+2) (2*r+2)) :
    RayonUnite687.good x r := by
  refine ⟨fun _ => a,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  constructor
  · intro avoid
    by_contra ne
    have cover : ∃ d, 2≤d ∧ d≤x ∧ n%d=a%d := by
      by_cases h : n<r+1
      · exact left n lo h
      · exact right n (by omega) (by omega)
    obtain ⟨d,two,cap,hit⟩ := cover
    have dvd := Nat.minFac_dvd d
    have prime := Nat.minFac_prime (show d≠1 by omega)
    have sm := (Nat.le_of_dvd (show 0<d by omega) dvd).trans cap
    apply avoid d.minFac (Nat.mem_primesLE.mpr ⟨sm,prime⟩)
    calc
      n%d.minFac = (n%d)%d.minFac := (Nat.mod_mod_of_dvd n dvd).symm
      _ = (a%d)%d.minFac := by rw [hit]
      _ = a%d.minFac := Nat.mod_mod_of_dvd a dvd
  · rintro rfl p hp
    obtain ⟨cap,prime⟩ := Nat.mem_primesLE.mp hp
    have two := prime.two_le
    exact of_decide_eq_true (List.all_eq_true.mp safe p (List.mem_range'_1.mpr ⟨two,by omega⟩))

end RayonDiviseur687
#print axioms RayonDiviseur687.from_slices
