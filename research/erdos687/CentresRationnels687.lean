import Mathlib.Tactic

namespace CentresRationnels687
open Finset

/-- Reading one additional residue of the quotient uses modulus D*p
even when p already divides D. -/
theorem lift_digit (D p n t b : ℤ) (nz : D≠0) :
    D*n-b ≡ D*t-b [ZMOD D*p] ↔ n ≡ t [ZMOD p] := by
  simp only [Int.modEq_iff_dvd]
  rw [show D*t-b-(D*n-b)=D*(t-n) by ring]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    exact mul_left_cancel₀ nz (hk.trans (mul_assoc D p k))
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk,mul_assoc]⟩

/-- A protected affine value with one large prime factor and a
small multiplier has no prime divisor in the intermediate band. -/
theorem protected_layer {D b n : ℤ} {m q p z x : ℕ}
    (shape : D*n-b=(m*q:ℕ) ∨ D*n-b= -((m*q:ℕ):ℤ))
    (pm : 0<m) (mz : m≤z) (zp : z<p) (px : p≤x) (xq : x<q)
    (pr : p.Prime) (qr : q.Prime) : ¬(p:ℤ)∣D*n-b := by
  intro h
  have cast : (p:ℤ)∣((m*q:ℕ):ℤ) := by
    rcases shape with e|e
    · rwa [e] at h
    · simpa only [e,dvd_neg] using h
  have prod : p∣m*q := by exact_mod_cast cast
  rcases pr.dvd_mul.mp prod with hm|hq
  · have le := Nat.le_of_dvd pm hm
    omega
  · have eqn := (Nat.prime_dvd_prime_iff_eq pr qr).mp hq
    omega

/-- Charge each protected site of an ordinary cover only to rows
which disagree with the indicated rational center. -/
theorem charge (S : Finset ℤ) (P : Finset ℕ) (D b : ℤ) (a : ℕ → ℤ)
    (protect : ∀ n∈S, ∀ p∈P, ¬(p:ℤ)∣D*n-b)
    (hit : ∀ n∈S, ∃ p∈P, n ≡ a p [ZMOD (p:ℤ)]) :
    S.card ≤ ∑ p∈P.filter (fun (p : ℕ) => ¬(p:ℤ)∣D*a p-b),
      (S.filter fun n => n ≡ a p [ZMOD (p:ℤ)]).card := by
  classical
  let row (p : ℕ) := S.filter fun n => n ≡ a p [ZMOD (p:ℤ)]
  have sub : S ⊆ (P.filter (fun (p : ℕ) => ¬(p:ℤ)∣D*a p-b)).biUnion row := by
    intro n hn
    obtain ⟨p,hp,same⟩ := hit n hn
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨hn,same⟩⟩
    intro hd
    have step : (p:ℤ) ∣ D*(a p-n) := dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp same) D
    apply protect n hn p hp
    convert dvd_sub hd step using 1
    ring
  exact (card_le_card sub).trans card_biUnion_le

/-- Different windows may use different rational centers and different
weights. All of them are tested against the same chosen residue at p. -/
theorem windows {ι : Type*} [Fintype ι] (S : ι → Finset ℤ) (P : Finset ℕ)
    (D b : ι → ℤ) (a : ℕ → ℤ) (w : ι → ℕ)
    (protect : ∀ i, ∀ n∈S i, ∀ p∈P, ¬(p:ℤ)∣D i*n-b i)
    (hit : ∀ i, ∀ n∈S i, ∃ p∈P, n ≡ a p [ZMOD (p:ℤ)]) :
    ∑ i, w i*(S i).card ≤ ∑ p∈P, ∑ i,
      if (p:ℤ)∣D i*a p-b i then 0
      else w i*((S i).filter fun n => n ≡ a p [ZMOD (p:ℤ)]).card := by
  classical
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have h := Nat.mul_le_mul_left (w i) (charge (S i) P (D i) (b i) a (protect i) (hit i))
  rw [sum_filter,mul_sum] at h
  simpa [mul_ite] using h

end CentresRationnels687
#print axioms CentresRationnels687.lift_digit
#print axioms CentresRationnels687.protected_layer
#print axioms CentresRationnels687.charge
#print axioms CentresRationnels687.windows
