import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace GeometrieCarres687
open Finset

def base (p q : ℕ) : Finset ℕ := {0,p,q,p+q}

/-- No third terminal prime can cover a pair inside this square.
The only possible divisor of the diagonal sum in the band would
be the midpoint, excluded when p,q are consecutive. -/
theorem foreign {s p q : ℕ} (sp : s.Prime) (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (notp : s≠p) (notq : s≠q) (outside : ¬(p<s ∧ s<q))
    (short : q-p<s) (low : s<p+q) (high : p+q<3*s) :
    Set.InjOn (fun n : ℕ => n%s) (base p q) := by
  have np : ¬s∣p := fun d => ((Nat.dvd_prime pp).mp d).elim sp.ne_one notp
  have nq : ¬s∣q := fun d => ((Nat.dvd_prime qp).mp d).elim sp.ne_one notq
  have ns : ¬s∣p+q := by
    rintro ⟨k,h⟩
    have lower : 2≤k := by
      by_contra! little
      have small := Nat.mul_le_mul_left s (show k≤1 by omega)
      omega
    have upper : k<3 := by
      by_contra! big
      have large := Nat.mul_le_mul_left s big
      omega
    have eqn : k=2 := by omega
    subst k
    exact outside ⟨by omega,by omega⟩
  have zp : 0%s≠p%s := fun h => np (Nat.dvd_of_mod_eq_zero (by simpa using h.symm))
  have zq : 0%s≠q%s := fun h => nq (Nat.dvd_of_mod_eq_zero (by simpa using h.symm))
  have zs : 0%s≠(p+q)%s := fun h => ns (Nat.dvd_of_mod_eq_zero (by simpa using h.symm))
  have pq : p%s≠q%s := by
    intro h
    have d := (Nat.modEq_iff_dvd' order.le).mp h
    exact (not_le_of_gt short) (Nat.le_of_dvd (by omega) d)
  have ps : p%s≠(p+q)%s := by
    intro h
    exact nq (by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right p q)).mp h)
  have qs : q%s≠(p+q)%s := by
    intro h
    exact np (by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_left q p)).mp h)
  intro a ha b hb eqn
  change a∈base p q at ha
  change b∈base p q at hb
  simp only [base,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> simp_all

/-- Scaling by a unit and translating the square preserves the conclusion. -/
theorem translated {p q s c : ℕ} (t : ℕ) (co : s.Coprime c)
    (injective : Set.InjOn (fun n : ℕ => n%s) (base p q)) :
    Set.InjOn (fun n : ℕ => n%s) ((base p q).image (fun n => t+c*n)) := by
  intro a ha b hb h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have m : i ≡ j [MOD s] := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' t h)
  rw [injective hi hj m]

end GeometrieCarres687
#print axioms GeometrieCarres687.foreign
#print axioms GeometrieCarres687.translated
