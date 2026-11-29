import GramCrible687
import MasseLigneCrible687

namespace EnergieArithmetique687
open Finset CorrelationCentre687 CorrelationCrible687 MasseLigneCrible687 GramCrible687

def weight (rs : List Row) (j : ℕ) : ℝ := mask rs j
def column (a : (p : ℕ) → ZMod p) (j p : ℕ) : ℝ := signRow (a p) j
noncomputable def main (rs : List Row) (H p : ℕ) : ℝ := 2*((H:ℝ)/p*density rs)

private theorem square {p : ℕ} (a : ZMod p) (distinct : a≠-a) (j : ℕ) :
    signRow a j*signRow a j=hit a j+hit (-a) j := by
  unfold signRow hit
  split_ifs <;> simp_all

private theorem diagonal (rs : List Row) (H : ℕ) {p : ℕ} [NeZero p] (a : (p : ℕ) → ZMod p)
    (distinct : a p≠ -(a p)) (co : p.Coprime (period rs)) (sep : separated rs) :
    |entry (range (H+1)) (weight rs) (column a) p p-main rs H p|≤2*(3:ℝ)^rs.length := by
  have eqn : entry (range (H+1)) (weight rs) (column a) p p =
      mass rs (a p) H + mass rs (-(a p)) H := by
    unfold entry mass weight column
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have e := congrArg (fun n : ℤ => (n:ℝ)) (square (a p) distinct j)
    push_cast at e ⊢
    linear_combination (mask rs j:ℝ)*e
  rw [eqn,main,abs_le]
  have a1 := abs_le.mp (estimate rs H (a p) co sep)
  have a2 := abs_le.mp (estimate rs H (-(a p)) co sep)
  constructor <;> linarith

private theorem different (rs : List Row) (H : ℕ) {p q : ℕ} [NeZero p] [NeZero q]
    (a : (p : ℕ) → ZMod p) (nz : a p≠0) (pq : p.Coprime q)
    (oldp : p.Coprime (period rs)) (oldq : q.Coprime (period rs)) (sep : separated rs) :
    |entry (range (H+1)) (weight rs) (column a) p q| ≤ (3:ℝ)^rs.length := by
  have raw := sifted rs H (a p) (a q) nz pq oldp oldq sep
  have zero : signRow (a p) 0=0 := by simp [signRow,hit,Ne.symm nz,nz]
  have extended : |∑ n ∈ range (H+1), signRow (a p) n*signRow (a q) n*mask rs n| ≤
      (3:ℤ)^rs.length := by rw [sum_range_succ']; simpa [zero] using raw
  have converted : |((∑ n ∈ range (H+1), signRow (a p) n*signRow (a q) n*mask rs n : ℤ):ℝ)| ≤
      (3:ℝ)^rs.length := by exact_mod_cast extended
  push_cast at converted
  simpa only [entry,weight,column,mul_comm,mul_left_comm,mul_assoc] using converted

/-- A finite relative energy estimate for actual congruence classes,
with no stochastic or orientation assumptions. The input inequality
specifies the target accuracy relative to the arithmetic main term. -/
theorem finite (rs : List Row) (H : ℕ) (P : Finset ℕ) (a : (p : ℕ) → ZMod p)
    (v : ℕ → ℝ) (eta : ℝ) (sep : separated rs)
    (prime : ∀ p∈P, p.Prime) (disjoint : ∀ p∈P, p.Coprime (period rs))
    (distinct : ∀ p∈P, a p≠ -(a p))
    (small : ∀ p∈P, (P.card:ℝ)*(2*(3:ℝ)^rs.length) ≤ eta*main rs H p) :
    |(∑ j ∈ range (H+1), weight rs j*(∑ p ∈ P, column a j p*v p)^2) -
      (∑ p ∈ P, main rs H p*(v p)^2)|≤eta*(∑ p ∈ P, main rs H p*(v p)^2) := by
  apply energy
  intro p hp
  let _ : NeZero p := ⟨(prime p hp).ne_zero⟩
  calc
    _ ≤ ∑ _q ∈ P, 2*(3:ℝ)^rs.length := by
      apply sum_le_sum
      intro q hq
      by_cases eqn : p=q
      · subst q
        simpa using diagonal rs H a (distinct p hp) (disjoint p hp) sep
      · let _ : NeZero q := ⟨(prime q hq).ne_zero⟩
        have nz : a p≠0 := by intro e; apply distinct p hp; simp [e]
        have h := different rs H a nz ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr eqn)
          (disjoint p hp) (disjoint q hq) sep
        simp only [eqn,if_false,sub_zero]
        linarith [show (0:ℝ)≤3^rs.length by positivity]
    _ ≤ _ := by simpa using small p hp

end EnergieArithmetique687
#print axioms EnergieArithmetique687.finite
