import CorrelationCrible687
import FenetresCorrelation687

namespace MasseLigneCrible687
open Finset CorrelationCentre687 CorrelationCrible687 FenetresCorrelation687

noncomputable def density : List Row → ℝ
  | [] => 1
  | r::rs => (1-2/(r.modulus:ℝ))*density rs

def mass {q : ℕ} (rs : List Row) (a : ZMod q) (H : ℕ) : ℝ :=
  ∑ j ∈ range (H+1), ((hit a j*mask rs j:ℤ):ℝ)

private theorem first {q : ℕ} [NeZero q] (a : ZMod q) (H : ℕ) :
    |mass [] a H-(H:ℝ)/q| ≤ 1 := by
  have eqn : (∑ n ∈ range (H+1), hit a n) = fiber q a.val H (fun _=>1) := by
    unfold fiber
    apply sum_congr rfl
    intro n _
    have eqv : (n : ZMod q)=a ↔ n%q=a.val := by
      rw [← ZMod.val_natCast]
      exact (ZMod.val_injective q).eq_iff.symm
    simp [hit,eqv]
  have dv : H/q*q+H%q=H := by rw [Nat.mul_comm,Nat.div_add_mod]
  have f := residue_sum (ZMod.val_lt a) (Nat.mod_lt H (NeZero.pos q)) (H/q) (fun _ => (1:ℤ))
  rw [dv] at f
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at f
  have lo : ((H/q:ℕ):ℝ) ≤ (H:ℝ)/q := by
    apply (le_div_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
    exact_mod_cast (show H/q*q≤H by omega)
  have hi : (H:ℝ)/q ≤ (H/q:ℕ)+1 := by
    apply (div_le_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
    have lt := Nat.mod_lt H (NeZero.pos q)
    exact_mod_cast (show H≤(H/q+1)*q by rw [Nat.add_mul]; omega)
  simp only [mass,mask,mul_one,←Int.cast_sum]
  rw [eqn,f,abs_le]
  split_ifs <;> simp only [Int.cast_add,Int.cast_one,Int.cast_zero,Int.cast_natCast] <;>
    constructor <;> linarith

private theorem split_mass {q : ℕ} (r : Row) (rs : List Row) (a : ZMod q)
    (co : q.Coprime r.modulus) (H : ℕ) :
    mass (r::rs) a H = mass rs a H -
      mass rs ((ZMod.chineseRemainder co).symm (a,r.residue)) H -
      mass rs ((ZMod.chineseRemainder co).symm (a,-r.residue)) H := by
  have K (n : ℕ) : keep r n=1-hit r.residue n-hit (-r.residue) n := by
    have ne := r.distinct
    unfold keep hit
    split_ifs <;> simp_all
  unfold mass
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [mask,K,←joint co]
  push_cast
  ring

/-- A single row sees the exact independent-product density, with a
uniform endpoint error at arbitrary sieve depth and modulus. -/
theorem estimate (rs : List Row) (H : ℕ) {q : ℕ} [NeZero q] (a : ZMod q)
    (co : q.Coprime (period rs)) (sep : separated rs) :
    |mass rs a H-(H:ℝ)/q*density rs| ≤ (3:ℝ)^rs.length := by
  induction rs generalizing q with
  | nil => simpa [density] using first a H
  | cons r rs ih =>
    let _ : NeZero r.modulus := ⟨r.nonzero⟩
    obtain ⟨qr,qt⟩ := Nat.coprime_mul_iff_right.mp (show q.Coprime (r.modulus*period rs) from co)
    obtain ⟨rt,tail⟩ := sep
    let E := ZMod.chineseRemainder qr
    have c := Nat.coprime_mul_iff_left.mpr ⟨qt,rt⟩
    have A := ih a qt tail
    have B := ih (E.symm (a,r.residue)) c tail
    have C := ih (E.symm (a,-r.residue)) c tail
    have mean : (H:ℝ)/q*density (r::rs) = (H:ℝ)/q*density rs -
        (H:ℝ)/(q*r.modulus:ℕ)*density rs - (H:ℝ)/(q*r.modulus:ℕ)*density rs := by
      simp only [density,Nat.cast_mul]
      field_simp
      <;> ring
    rw [mean,split_mass r rs a qr]
    dsimp only [E] at B C
    simp only [List.length_cons,pow_succ]
    rw [abs_le] at *
    constructor <;> linarith

end MasseLigneCrible687
#print axioms MasseLigneCrible687.estimate
