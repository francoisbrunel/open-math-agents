import PrefixePrescrit687

namespace EntiersRugueux687
open Finset PrefixePrescrit687

/-- Only integers with no prime divisor at most w remain after
assigning the zero class through w. -/
def RoughCover (w x H : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ n ∈ Icc 1 H, (∀ p ≤ w, Nat.Prime p → ¬p ∣ n) →
    ∃ p ≤ x, w < p ∧ Nat.Prime p ∧ n ≡ a p [MOD p]

theorem rows_iff {w x H : ℕ} (wx : w ≤ x) :
    RoughCover w x H ↔
    ∃ a : ℕ → ℕ, (∀ p ≤ w, Nat.Prime p → a p=0) ∧ Covers x H a := by
  classical
  constructor
  · rintro ⟨b,large⟩
    let a (p : ℕ) := if p ≤ w then 0 else b p
    refine ⟨a,fun p hp _ => by simp [a,hp],?_⟩
    intro n hn
    by_cases rough : ∀ p ≤ w, Nat.Prime p → ¬p ∣ n
    · obtain ⟨p,hp,big,pr,hit⟩ := large n hn rough
      exact ⟨p,hp,pr,by simpa [a,not_le.mpr big] using hit⟩
    · push_neg at rough
      obtain ⟨p,hp,pr,dvd⟩ := rough
      exact ⟨p,hp.trans wx,pr,by simpa [a,hp,Nat.ModEq] using Nat.mod_eq_zero_of_dvd dvd⟩
  · rintro ⟨a,small,full⟩
    refine ⟨a,?_⟩
    intro n hn rough
    obtain ⟨p,hp,pr,hit⟩ := full n hn
    refine ⟨p,hp,lt_of_not_ge (fun early => rough p early pr ?_),pr,hit⟩
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq,small p early pr] using hit)

/-- A covered interval yields a covering of rough integers by the
remaining primes alone, with a uniform explicit length loss. -/
theorem from_cover {w x H : ℕ} (wx : w ≤ x) {a : ℕ → ℕ} (cover : Covers x H a) :
    RoughCover w x (H-((∏ p ∈ (range (w+1)).filter Nat.Prime, p)-1)) := by
  let P := (range (w+1)).filter Nat.Prime
  obtain ⟨b,fixed,cv⟩ := prescribe P (fun _ hp => (mem_filter.mp hp).2) a (fun _ => 0) cover
  apply (rows_iff wx).mpr
  exact ⟨b,fun p hp pr => fixed p (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩),cv⟩

/-- Each full block has the same rough columns, and every column uses
the same late residue at a given prime. -/
theorem whole_blocks {M w x k : ℕ} (pos : 0 < M)
    (period : ∀ p ≤ w, Nat.Prime p → p ∣ M) :
    RoughCover w x (k*M) ↔ ∃ a : ℕ → ℕ, ∀ j < k, ∀ r ∈ Icc 1 M,
      (∀ p ≤ w, Nat.Prime p → ¬p ∣ r) → ∃ p ≤ x, w < p ∧ Nat.Prime p ∧
        M*j+r ≡ a p [MOD p] := by
  have same (j r p : ℕ) (hp : p ≤ w) (pr : p.Prime) :
      p ∣ M*j+r ↔ p ∣ r := Nat.dvd_add_right (dvd_mul_of_dvd_left (period p hp pr) j)
  constructor
  · rintro ⟨a,cov⟩
    refine ⟨a,?_⟩
    intro j hj r hr rough
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    have edge := Nat.mul_le_mul_left M (show j+1 ≤ k by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M k] at edge
    exact cov _ (mem_Icc.mpr ⟨by omega,by omega⟩)
      (fun p hp pr h => rough p hp pr ((same j r p hp pr).mp h))
  · rintro ⟨a,cov⟩
    refine ⟨a,?_⟩
    intro n hn rough
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    let j := (n-1)/M
    let r := (n-1)%M+1
    have decomp : M*j+r=n := by
      have := Nat.mod_add_div (n-1) M
      dsimp [j,r]; omega
    have hj : j < k := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have hr : r ∈ Icc 1 M := by
      have := Nat.mod_lt (n-1) pos
      dsimp [r]; exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [← decomp] at rough ⊢
    exact cov j hj r hr (fun p hp pr h => rough p hp pr ((same j r p hp pr).mpr h))

end EntiersRugueux687
#print axioms EntiersRugueux687.rows_iff
#print axioms EntiersRugueux687.from_cover
#print axioms EntiersRugueux687.whole_blocks
