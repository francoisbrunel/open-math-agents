import Plein1583_6275
import Retouches1583_6272

namespace SeuilRetouches1583
open Finset Retouches1583_6272
abbrev nextRow := Plein1583_6275.At250.residue

theorem covers (n : ℕ) (lo : 1≤n) (hi : n≤6275) :
    ∃ p∈(1583:ℕ).primesLE, n%p=nextRow%p := by
  obtain ⟨d,two,cap,hit⟩ := Plein1583_6275.At250.full_slice n lo (by omega)
  have dvd := Nat.minFac_dvd d
  refine ⟨d.minFac,Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) dvd).trans cap,
    Nat.minFac_prime (by omega)⟩,?_⟩
  calc
    _ = (n%d)%d.minFac := (Nat.mod_mod_of_dvd n dvd).symm
    _ = (nextRow%d)%d.minFac := by rw [hit]
    _ = _ := Nat.mod_mod_of_dvd _ dvd

theorem changed : ((1583:ℕ).primesLE.filter fun p => old%p≠nextRow%p)={1409,1447,1567} := by
  have audit : pool.all (fun a => decide (old%a.p≠nextRow%a.p ↔
      a.p=1409 ∨ a.p=1447 ∨ a.p=1567))=true := by decide +kernel
  ext p
  constructor
  · intro hp
    obtain ⟨pr,ne⟩ := mem_filter.mp hp
    obtain ⟨a,ha,rfl⟩ := liftPrime pr
    simpa using (of_decide_eq_true (List.all_eq_true.mp audit a ha)).mp ne
  · intro hp
    rcases (show p=1409 ∨ p=1447 ∨ p=1567 by simpa using hp) with rfl|rfl|rfl <;>
      apply mem_filter.mpr <;> constructor <;> first
        | apply Nat.mem_primesLE.mpr; exact ⟨by decide,by decide +kernel⟩
        | decide +kernel

end SeuilRetouches1583
#print axioms SeuilRetouches1583.covers
#print axioms SeuilRetouches1583.changed
