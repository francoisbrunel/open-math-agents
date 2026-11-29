import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ChoixPhases687

private theorem lift_pos {M : ℕ} [NeZero M] (d : ZMod M) :
    ∃ n : ℕ, 0<n ∧ n≤M ∧ (n : ZMod M)=d := by
  refine ⟨(d-1).val+1, by omega, ?_, ?_⟩
  · have := ZMod.val_lt (d-1)
    omega
  · push_cast
    rw [ZMod.natCast_zmod_val]
    ring

/-- Realize any pair of prescribed earlier-sieve phases as the two
opposite-pair centers for a single choice of later signed rows. -/
theorem phases {M p q : ℕ} [NeZero M] (large : 8*M<p) (ordered : p<q)
    (c half d₁ d₂ : ZMod M) (unit : c*(p*q : ℕ)=1) (two : 2*half=1) :
    ∃ s t : ℕ, 0<s ∧ s≤M ∧ 2*M<t ∧ t≤3*M ∧
      0<t*q-s*p ∧ 2*(t*q+s*p)<p*q ∧
      c*((t*q+s*p : ℕ) : ZMod M)=d₁ ∧ c*((t*q-s*p : ℕ) : ZMod M)=d₂ := by
  obtain ⟨s,sp,sl,S⟩ := lift_pos ((q : ZMod M)*half*(d₁-d₂))
  obtain ⟨b,bp,bl,B⟩ := lift_pos ((p : ZMod M)*half*(d₁+d₂))
  let t := 2*M+b
  have tl : t≤3*M := by dsimp [t]; omega
  have tp : 2*M<t := by dsimp [t]; omega
  have T : (t : ZMod M)=(p : ZMod M)*half*(d₁+d₂) := by
    dsimp [t]
    push_cast
    simpa using B
  have Mpos := NeZero.pos M
  have pq : s*p<t*q := by
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) ordered.le (by omega)
  have bound : 2*(t*q+s*p)<p*q := by
    calc
      2*(t*q+s*p) ≤ 2*((3*M)*q+M*q) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ tl) (Nat.mul_le_mul sl ordered.le))
      _ = (8*M)*q := by ring
      _ < p*q := Nat.mul_lt_mul_of_pos_right large (by omega)
  refine ⟨s,t,sp,sl,tp,tl,by omega,bound,?_,?_⟩
  · push_cast at unit ⊢
    rw [T,S]
    linear_combination (2*half*d₁)*unit + d₁*two
  · rw [Nat.cast_sub pq.le]
    push_cast at unit ⊢
    rw [T,S]
    linear_combination (2*half*d₂)*unit + d₂*two

end ChoixPhases687
#print axioms ChoixPhases687.phases
