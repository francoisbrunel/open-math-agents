import PrefixePrescrit687
import TrancheRiche687

namespace ListesCoherentes687
open Finset PrefixePrescrit687

/-- On a progression preserving prescribed coordinates, count each forbidden
residue separately and discard overlaps only in the favourable direction. -/
theorem find_shift (Q : Finset ℕ) (M K : ℕ) (F : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (units : ∀ p ∈ Q, p.Coprime M)
    (room : (∑ p ∈ Q, (F p).card*(K/p+1)) ≤ K) :
    ∃ j ≤ K, ∀ p ∈ Q, ∀ r ∈ F p, ¬ r+M*j ≡ a p [MOD p] := by
  classical
  let bad (p : ℕ) := (F p).biUnion fun r => TrancheRiche687.row r M K p (a p)
  have bound (p : ℕ) (hp : p ∈ Q) : (bad p).card ≤ (F p).card*(K/p+1) := by
    calc
      _ ≤ ∑ r ∈ F p, (TrancheRiche687.row r M K p (a p)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ F p, (K/p+1) := sum_le_sum fun r _ =>
        TrancheRiche687.row_capacity r M K p (a p) (units p hp)
      _ = _ := by simp
  have size : (Q.biUnion bad).card < (range (K+1)).card := by
    rw [card_range]
    exact (card_biUnion_le.trans (sum_le_sum bound)).trans_lt (Nat.lt_succ_of_le room)
  obtain ⟨j,hj,out⟩ := not_subset.mp (fun h => size.not_ge (card_le_card h))
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  intro p hp r hr hit
  exact out (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hj,hit⟩⟩⟩)

theorem count_floor (Q : Finset ℕ) (F : ℕ → Finset ℕ) (K : ℕ)
    (pr : ∀ p ∈ Q, p.Prime) :
    ((∑ p ∈ Q, (F p).card*(K/p+1) : ℕ):ℝ) ≤
      (K:ℝ)*(∑ p ∈ Q, ((F p).card:ℝ)/p) + ∑ p ∈ Q, ((F p).card:ℝ) := by
  have pt (p : ℕ) (hp : p ∈ Q) : ((F p).card:ℝ)*(↑(K/p):ℝ) ≤
      (K:ℝ)*(((F p).card:ℝ)/p) := by
    have pos : (0:ℝ)<p := by exact_mod_cast (pr p hp).pos
    have div : (↑(K/p):ℝ)*p ≤ K := by exact_mod_cast Nat.div_mul_le_self K p
    rw [← mul_div_assoc,le_div_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left div (show (0:ℝ)≤(F p).card by positivity)]
  push_cast
  simp_rw [mul_add,mul_one]
  rw [sum_add_distrib,mul_sum]
  exact add_le_add (sum_le_sum pt) le_rfl

theorem half_budget (Q : Finset ℕ) (F : ℕ → Finset ℕ) (pr : ∀ p ∈ Q, p.Prime)
    (budget : (∑ p ∈ Q, ((F p).card:ℝ)/p) ≤ 1/2) :
    let K := 2*∑ p ∈ Q, (F p).card
    (∑ p ∈ Q, (F p).card*(K/p+1)) ≤ K := by
  dsimp only
  generalize hk : 2*∑ p ∈ Q, (F p).card = K
  have real_eq := congrArg (fun n : ℕ => (n:ℝ)) hk
  push_cast at real_eq
  have h := (count_floor Q F K pr).trans (add_le_add
    (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg K)) le_rfl)
  exact_mod_cast (h.trans (show (K:ℝ)*(1/2) + ∑ p ∈ Q, ((F p).card:ℝ) ≤ K by linarith))

/-- Arbitrary prescribed primes and arbitrary forbidden tail lists. -/
theorem normalized (x H : ℕ) (source : ℕ → ℕ) (covered : Covers x H source)
    (P Q : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (qpr : ∀ p ∈ Q, p.Prime) (F : ℕ → Finset ℕ) (f : ℕ → ℕ)
    (units : ∀ q ∈ Q, q.Coprime (∏ p ∈ P, p))
    (budget : (∑ p ∈ Q, ((F p).card:ℝ)/p) ≤ 1/2) :
    let M := ∏ p ∈ P, p
    let K := 2*∑ p ∈ Q, (F p).card
    ∃ b : ℕ → ℕ, (∀ p ∈ P, b p=f p) ∧ (∀ p ∈ Q, b p%p ∉ F p) ∧
      Covers x (H-((M-1)+M*K)) b := by
  classical
  let M := ∏ p ∈ P, p
  let K := 2*∑ p ∈ Q, (F p).card
  obtain ⟨a,af,cov⟩ := PrefixePrescrit687.prescribe P pr source f covered
  obtain ⟨j,hj,avoid⟩ := find_shift Q M K F a units (half_budget Q F qpr budget)
  let t := M*j
  let b (p : ℕ) := if p ∈ P then f p else a p+p-t%p
  have coord (p : ℕ) (prime : p.Prime) : t+b p ≡ a p [MOD p] := by
    by_cases hp : p ∈ P
    · have dm : p ∣ M := dvd_prod_of_mem (fun n => n) hp
      have dt : p ∣ t := dvd_mul_of_dvd_left dm j
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dt,b,hp,af p hp]
    · have eqn : t%p+b p=a p+p := by
        have := Nat.mod_lt t prime.pos
        simp only [b,if_neg hp]; omega
      have tm : t ≡ t%p [MOD p] := by simp [Nat.ModEq]
      simpa only [eqn,Nat.ModEq,Nat.add_mod_right] using tm.add_right (b p)
  refine ⟨b,fun p hp => by simp [b,hp],?_,?_⟩
  · intro p hp banned
    have h : b p % p ≡ b p [MOD p] := by simp [Nat.ModEq]
    have hit := coord p (qpr p hp)
    exact avoid p hp _ banned ((h.add_right t).trans (by simpa [Nat.add_comm] using hit))
  · intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    change n ≤ H - ((M-1)+M*K) at hi
    have tk : t ≤ M*K := Nat.mul_le_mul_left M hj
    have hroom : t+n ≤ H - (M-1) := by omega
    obtain ⟨p,hp,prime,hit⟩ := cov (t+n) (mem_Icc.mpr ⟨by omega,hroom⟩)
    exact ⟨p,hp,prime,(hit.trans (coord p prime).symm).add_left_cancel' t⟩

end ListesCoherentes687
#print axioms ListesCoherentes687.half_budget
#print axioms ListesCoherentes687.normalized
