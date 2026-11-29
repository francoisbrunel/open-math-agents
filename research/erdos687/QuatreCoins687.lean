import GeometrieCarres687

namespace QuatreCoins687
open Finset

def corner (t c p q : ℕ) (i j : Bool) :=
  t+(if i then c*p else 0)+(if j then c*q else 0)

/-- A p-row fixes the second square coordinate and a q-row the first.
For any chosen residues some corner escapes both. -/
theorem escapes {p q c : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pc : p.Coprime c) (qc : q.Coprime c) (t a b : ℕ) :
    ∃ i j : Bool, corner t c p q i j %p≠a%p ∧ corner t c p q i j %q≠b%q := by
  have nond {s w : ℕ} (sp : s.Prime) (wp : w.Prime) (sw : s≠w) (co : s.Coprime c) :
      t%s≠(t+c*w)%s := by
    intro h
    have d : s∣c*w := by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right t (c*w))).mp h
    have dw := co.dvd_of_dvd_mul_left d
    exact ((Nat.dvd_prime wp).mp dw).elim sp.ne_one sw
  have pj := nond pp qp ne pc
  have qi := nond qp pp ne.symm qc
  have choose {s w r : ℕ} (hn : t%s≠(t+c*w)%s) :
      ∃ j : Bool,(t+(if j then c*w else 0))%s≠r%s := by
    by_cases h : t%s=r%s
    · exact ⟨true,fun e => hn (h.trans e.symm)⟩
    · exact ⟨false,by simpa using h⟩
  obtain ⟨i,hi⟩ := choose (r:=b) qi
  obtain ⟨j,hj⟩ := choose (r:=a) pj
  refine ⟨i,j,?_,?_⟩
  · cases i <;> cases j <;> simpa [corner,Nat.add_mod,Nat.mul_mod] using hj
  · cases i <;> cases j <;> simpa [corner,Nat.add_mod,Nat.mul_mod] using hi

end QuatreCoins687
#print axioms QuatreCoins687.escapes
