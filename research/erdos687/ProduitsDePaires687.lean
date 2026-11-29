import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ProduitsDePaires687

/-- For a unit vertex, two distinct neighbours in a short cluster
cannot use the same residue of p on the edge products. -/
theorem unique_neighbour {p b u Q i j : ℕ} (unit : p.Coprime u)
    (hi : i < p) (hj : j < p)
    (same : b+u*(Q+i) ≡ b+u*(Q+j) [MOD p]) : i=j := by
  have h := Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_left_cancel' b same)
  have res := Nat.ModEq.add_left_cancel' Q h
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using res

/-- Three edges in one row force exact collinearity of the pairs
(sum of shifts, product of shifts) as soon as the determinant lifts. -/
theorem three_edges {p b Q s₁ s₂ s₃ v₁ v₂ v₃ : ℕ}
    (one : b+Q*s₁+v₁ ≡ b+Q*s₂+v₂ [MOD p])
    (two : b+Q*s₂+v₂ ≡ b+Q*s₃+v₃ [MOD p])
    (lo : s₁*v₂+s₂*v₃+s₃*v₁ < p) (hi : s₁*v₃+s₂*v₁+s₃*v₂ < p) :
    s₁*v₂+s₂*v₃+s₃*v₁ = s₁*v₃+s₂*v₁+s₃*v₂ := by
  have e₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr one
  have e₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr two
  have congr : s₁*v₂+s₂*v₃+s₃*v₁ ≡ s₁*v₃+s₂*v₁+s₃*v₂ [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast at e₁ e₂ ⊢
    linear_combination ((s₃:ZMod p)-s₂)*e₁ + ((s₁:ZMod p)-s₂)*e₂
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] using congr

/-- Covering all edge products needs at least |V|-1 distinct prime rows,
including when the choice of the primes is itself free. -/
theorem edge_budget (V P : Finset ℕ) (a : ℕ → ℕ) (b : ℕ)
    (vertices : ∀ u ∈ V, Nat.Prime u) (primes : ∀ p ∈ P, Nat.Prime p)
    (separate : ∀ p ∈ P, ∀ v ∈ V, ∀ w ∈ V, v ≡ w [MOD p] → v=w)
    (covered : ∀ u ∈ V, ∀ v ∈ V, v ≠ u → ∃ p ∈ P, b+u*v ≡ a p [MOD p]) :
    V.card ≤ P.card+1 := by
  classical
  by_cases sub : V ⊆ P
  · exact (Finset.card_le_card sub).trans (by omega)
  obtain ⟨u,hu,out⟩ := Finset.not_subset.mp sub
  let W := V.erase u
  have get (v : ↥W) := covered u hu v.val (Finset.mem_erase.mp v.property).2
    (Finset.mem_erase.mp v.property).1
  choose f hf using get
  let label (v : ↥W) : ↥P := ⟨f v,(hf v).1⟩
  have inj : Function.Injective label := by
    intro v w same
    have eq : f v = f w := congrArg Subtype.val same
    have pair := (hf v).2.trans (by simpa only [eq] using (hf w).2.symm :
      a (f v) ≡ b+u*w.val [MOD f v])
    have unit : (f v).Coprime u := (Nat.coprime_primes (primes _ (hf v).1) (vertices u hu)).mpr
      (fun he => out (he ▸ (hf v).1))
    apply Subtype.ext
    exact separate _ (hf v).1 _ (Finset.mem_erase.mp v.property).2 _
      (Finset.mem_erase.mp w.property).2
      (Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_left_cancel' b pair))
  have small : W.card ≤ P.card := by simpa using Fintype.card_le_of_injective label inj
  change (V.erase u).card ≤ P.card at small
  rw [Finset.card_erase_of_mem hu] at small
  omega

/-- Conversely every point on the rational line through two hits belongs
to their modular row when their first coordinates differ modulo p. -/
theorem line_recovers_row {p b Q s₁ s₂ s₃ v₁ v₂ v₃ : ℕ} [Fact p.Prime]
    (distinct : ¬ s₁ ≡ s₂ [MOD p])
    (one : b+Q*s₁+v₁ ≡ b+Q*s₂+v₂ [MOD p])
    (col : s₁*v₂+s₂*v₃+s₃*v₁ = s₁*v₃+s₂*v₁+s₃*v₂) :
    b+Q*s₁+v₁ ≡ b+Q*s₃+v₃ [MOD p] := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr one
  have det := congrArg (fun n : ℕ => (n : ZMod p)) col
  have nz : (s₁:ZMod p)-s₂ ≠ 0 := fun same =>
    distinct ((ZMod.natCast_eq_natCast_iff ..).mp (sub_eq_zero.mp same))
  push_cast at e det
  have vanishes : ((s₁:ZMod p)-s₂)*
      ((b+Q*s₁+v₁)-(b+Q*s₃+v₃) : ZMod p) = 0 := by
    linear_combination ((s₁:ZMod p)-s₃)*e + det
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanishes).resolve_left nz)

end ProduitsDePaires687
#print axioms ProduitsDePaires687.unique_neighbour
#print axioms ProduitsDePaires687.three_edges
#print axioms ProduitsDePaires687.edge_budget
#print axioms ProduitsDePaires687.line_recovers_row
