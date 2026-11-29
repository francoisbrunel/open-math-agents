import BandeOrthogonale687
import BiaisCollectif687

namespace DemandeSignee687
open Finset CorrelationCrible687 MasseLigneCrible687 EnergieArithmetique687

private theorem weight_nonneg (rs : List Row) (j : ℕ) : 0≤weight rs j := by
  unfold weight
  induction rs with
  | nil => simp [mask]
  | cons r rs ih =>
    simp only [mask,Int.cast_mul]
    apply mul_nonneg _ ih
    unfold keep
    split_ifs <;> norm_num

/-- Uniform control of the signed bias on a prescribed set of sites;
the selected residue at each prime may depend on those sites. -/
theorem bound (rs : List Row) {B H : ℕ} (large : 2≤B) (square : B^2≤H)
    (P : Finset ℕ) (subset : P⊆B.primesLE) (a : (p : ℕ) → ZMod p) (b : ℕ → ℝ)
    (sep : separated rs) (odd : ∀ r∈rs, 2<r.modulus)
    (disjoint : ∀ p∈P, p.Coprime (period rs)) (distinct : ∀ p∈P, a p≠ -(a p)) :
    (∑ p ∈ P, (∑ j ∈ range (H+1),weight rs j*b j*column a j p)^2/main rs H p) ≤
      (1+8*(3:ℝ)^rs.length/(density rs*Real.log B))*
        ∑ j ∈ range (H+1),weight rs j*(b j)^2 := by
  have vol := BandeOrthogonale687.density_pos rs odd
  have lp := Real.log_pos (show (1:ℝ)<B by exact_mod_cast (show 1<B by omega))
  have height : 0<H := lt_of_lt_of_le (Nat.pow_pos (by omega)) square
  apply BiaisCollectif687.dual
  · positivity
  · intro p hp
    have pp := (Nat.mem_primesLE.mp (subset hp)).2.pos
    unfold main
    positivity
  · intro j _
    exact weight_nonneg rs j
  · intro v
    have hi := (abs_le.mp (BandeOrthogonale687.bound rs large square P subset a v sep odd disjoint distinct)).2
    rw [add_mul,one_mul]
    linarith

end DemandeSignee687
#print axioms DemandeSignee687.bound
