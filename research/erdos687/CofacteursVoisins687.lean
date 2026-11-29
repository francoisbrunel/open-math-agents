import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace CofacteursVoisins687

/-- If three geometric layers meet one residue, in a sufficiently
short cofactor interval the first two shifts agree modulo the upper ratio. -/
theorem three_layers {p Q L U V i j k : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L)
    (short : ((V+1)*U+V)*L < p)
    (one : Q+i ≡ (U+1)*(Q+j) [MOD p])
    (two : Q+j ≡ (V+1)*(Q+k) [MOD p]) : i ≡ j [MOD V+1] := by
  have e₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr one
  have e₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr two
  have congr : V*i+(V+1)*U*k ≡ ((V+1)*U+V)*j [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast at e₁ e₂ ⊢
    linear_combination (V : ZMod p)*e₁ - (U : ZMod p)*e₂
  have small₁ : V*i+(V+1)*U*k < p := by
    have a := Nat.mul_le_mul_left V hi
    have b := Nat.mul_le_mul_left ((V+1)*U) hk
    rw [Nat.add_mul] at short
    omega
  have small₂ := lt_of_le_of_lt (Nat.mul_le_mul_left ((V+1)*U+V) hj) short
  have eq : V*i+(V+1)*U*k = ((V+1)*U+V)*j := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt small₁,Nat.mod_eq_of_lt small₂] using congr
  have rearr : (V+1)*(i+U*k)+j = (V+1)*((U+1)*j)+i := by
    nlinarith only [eq]
  have red := congrArg (fun a => a % (V+1)) rearr
  simpa [Nat.ModEq,Nat.add_mod] using red.symm

/-- An interval shorter than the upper ratio rules out three hits
with distinct first and second cofactor shifts. -/
theorem no_three {p Q L U V i j k : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L)
    (distinct : i ≠ j) (narrow : L < V+1) (short : ((V+1)*U+V)*L < p)
    (one : Q+i ≡ (U+1)*(Q+j) [MOD p]) (two : Q+j ≡ (V+1)*(Q+k) [MOD p]) : False := by
  have h := three_layers hi hj hk short one two
  apply distinct
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hi.trans_lt narrow), Nat.mod_eq_of_lt (hj.trans_lt narrow)] using h

end CofacteursVoisins687
#print axioms CofacteursVoisins687.three_layers
#print axioms CofacteursVoisins687.no_three
