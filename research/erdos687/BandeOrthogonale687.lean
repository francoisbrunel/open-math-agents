import Comptage687
import EnergieArithmetique687

namespace BandeOrthogonale687
open Finset CorrelationCrible687 MasseLigneCrible687 EnergieArithmetique687 Filter

theorem density_pos (rs : List Row) (odd : ∀ r∈rs, 2<r.modulus) : 0<density rs := by
  induction rs with
  | nil => norm_num [density]
  | cons r rs ih =>
    have mod : (2:ℝ)<r.modulus := by exact_mod_cast odd r (by simp)
    have tail := ih (fun t ht => odd t (by simp [ht]))
    apply mul_pos _ tail
    apply sub_pos.mpr
    exact (div_lt_one (by linarith)).mpr mod

/-- At every H at least B squared, all rows in any prime subset
through B are simultaneously almost orthogonal for a fixed old sieve.
The displayed relative error tends to zero as B grows. -/
theorem bound (rs : List Row) {B H : ℕ} (large : 2≤B) (square : B^2≤H)
    (P : Finset ℕ) (subset : P⊆B.primesLE) (a : (p : ℕ) → ZMod p) (v : ℕ → ℝ)
    (sep : separated rs) (odd : ∀ r∈rs, 2<r.modulus)
    (disjoint : ∀ p∈P, p.Coprime (period rs)) (distinct : ∀ p∈P, a p≠ -(a p)) :
    |(∑ j ∈ range (H+1), weight rs j*(∑ p ∈ P,column a j p*v p)^2) -
      (∑ p ∈ P,main rs H p*(v p)^2)| ≤
      (8*(3:ℝ)^rs.length/(density rs*Real.log B))*(∑ p ∈ P,main rs H p*(v p)^2) := by
  have vol := density_pos rs odd
  have logpos := Real.log_pos (show (1:ℝ)<B by exact_mod_cast (show 1<B by omega))
  have count : (P.card:ℝ) ≤ 8*B/Real.log B := by
    have cap := card_le_card subset
    rw [Nat.primesLE_card_eq_primeCounting] at cap
    exact (show (P.card:ℝ)≤(Nat.primeCounting B:ℝ) by exact_mod_cast cap).trans
      (Comptage687.prime_count_eight large)
  apply finite rs H P a v _ sep (fun p hp => (Nat.mem_primesLE.mp (subset hp)).2) disjoint distinct
  intro p hp
  have info := Nat.mem_primesLE.mp (subset hp)
  have pp : (0:ℝ)<p := by exact_mod_cast info.2.pos
  have hor : B*p≤H := (Nat.mul_le_mul_left B info.1).trans (by simpa [pow_two] using square)
  have scale : (B:ℝ)≤(H:ℝ)/p := (le_div_iff₀ pp).mpr (by exact_mod_cast hor)
  calc
    _ ≤ (8*B/Real.log B)*(2*(3:ℝ)^rs.length) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = (8*(3:ℝ)^rs.length/(density rs*Real.log B))*(2*((B:ℝ)*density rs)) := by
      field_simp
      <;> ring
    _ ≤ _ := by unfold main; gcongr

end BandeOrthogonale687
#print axioms BandeOrthogonale687.bound
