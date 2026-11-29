import CorrelationCentre687

namespace CorrelationCrible687
open CorrelationCentre687 Finset

/-- The two forbidden residues of a protected odd row, after parity is removed. -/
structure Row where
  modulus : ℕ
  nonzero : modulus ≠ 0
  residue : ZMod modulus
  distinct : residue ≠ -residue

def period (rows : List Row) : ℕ := (rows.map Row.modulus).prod

def separated : List Row → Prop
  | [] => True
  | r :: rs => r.modulus.Coprime (period rs) ∧ separated rs

def keep (r : Row) (n : ℕ) : ℤ :=
  if (n : ZMod r.modulus) = r.residue ∨ (n : ZMod r.modulus) = -r.residue then 0 else 1

def mask : List Row → ℕ → ℤ
  | [], _ => 1
  | r :: rs, n => keep r n * mask rs n

private theorem keep_hits (r : Row) (n : ℕ) :
    keep r n = 1 - hit r.residue n - hit (-r.residue) n := by
  have dis := r.distinct
  unfold keep hit
  split_ifs <;> simp_all

private theorem split_row {q : ℕ} (b : ZMod q) (r : Row) (co : q.Coprime r.modulus)
    (n : ℕ) :
    signRow b n * keep r n = signRow b n -
      signRow ((ZMod.chineseRemainder co).symm (b,r.residue)) n -
      signRow ((ZMod.chineseRemainder co).symm (b,-r.residue)) n := by
  let E := ZMod.chineseRemainder co
  have left : -E.symm (b,r.residue) = E.symm (-b,-r.residue) := by
    simpa using (E.symm.map_neg (b,r.residue)).symm
  have right : -E.symm (b,-r.residue) = E.symm (-b,r.residue) := by
    simpa using (E.symm.map_neg (b,-r.residue)).symm
  rw [keep_hits]
  unfold signRow
  rw [sub_mul, mul_sub, mul_sub, mul_sub, mul_sub]
  simp only [mul_one, joint co, E] at *
  rw [left,right]
  ring

/-- After sieving out both signed classes for each previous row, the
correlation bound is independent of the length and all the moduli. -/
theorem sifted (rows : List Row) (h : ℕ) {p q : ℕ} [NeZero p] [NeZero q]
    (a : ZMod p) (b : ZMod q) (ha : a≠0) (cop : p.Coprime q)
    (ps : p.Coprime (period rows)) (qs : q.Coprime (period rows)) (sep : separated rows) :
    |∑ j ∈ range h, signRow a (j+1) * signRow b (j+1) * mask rows (j+1)| ≤
      (3:ℤ)^rows.length := by
  induction rows generalizing q with
  | nil => simpa [mask] using correlation cop a b ha h
  | cons r rs ih =>
    have _ : NeZero r.modulus := ⟨r.nonzero⟩
    have pm : p.Coprime (r.modulus * period rs) := ps
    have qm : q.Coprime (r.modulus * period rs) := qs
    obtain ⟨pr,pt⟩ := Nat.coprime_mul_iff_right.mp pm
    obtain ⟨qr,qt⟩ := Nat.coprime_mul_iff_right.mp qm
    obtain ⟨rt,tail⟩ := sep
    let E := ZMod.chineseRemainder qr
    let u := E.symm (b,r.residue)
    let v := E.symm (b,-r.residue)
    let F {d : ℕ} (c : ZMod d) (j : ℕ) :=
      signRow a (j+1) * signRow c (j+1) * mask rs (j+1)
    have bind (j : ℕ) : signRow a (j+1)*signRow b (j+1)*mask (r::rs) (j+1) =
        F b j - F u j - F v j := by
      change _ * _ * (keep r (j+1) * mask rs (j+1)) = _
      rw [show signRow a (j+1)*signRow b (j+1)*(keep r (j+1)*mask rs (j+1)) =
          signRow a (j+1)*(signRow b (j+1)*keep r (j+1))*mask rs (j+1) by ring,
          split_row b r qr]
      dsimp [F,u,v,E]
      ring
    have c1 := Nat.coprime_mul_iff_right.mpr ⟨cop,pr⟩
    have c2 := Nat.coprime_mul_iff_left.mpr ⟨qt,rt⟩
    have b0 : |∑ j ∈ range h, F b j| ≤ (3:ℤ)^rs.length := ih b cop pt qt tail
    have b1 : |∑ j ∈ range h, F u j| ≤ (3:ℤ)^rs.length := ih u c1 pt c2 tail
    have b2 : |∑ j ∈ range h, F v j| ≤ (3:ℤ)^rs.length := ih v c1 pt c2 tail
    simp only [bind, sum_sub_distrib, List.length_cons, pow_succ]
    rw [abs_le] at *
    constructor <;> omega

private def five : Row := ⟨5, by decide, 1, by decide⟩

/-- One earlier prime already attains the factor three, with both
tested primes strictly larger than the sieve modulus. -/
theorem sharp_one :
    (∑ j ∈ range 82, signRow (2 : ZMod 7) (j+1) *
      signRow (5 : ZMod 11) (j+1) * mask [five] (j+1)) = -3 := by decide +kernel

end CorrelationCrible687
#print axioms CorrelationCrible687.sifted
#print axioms CorrelationCrible687.sharp_one
