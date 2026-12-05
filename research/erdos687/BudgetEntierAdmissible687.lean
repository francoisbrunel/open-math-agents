import TransfertAdmissible687

namespace BudgetEntierAdmissible687
open Finset TransfertAdmissible687

/-- Invert the successive deletions using integers after each prime. -/
def inverseCap : List ℕ → ℕ → ℕ
  | [], R => R
  | q :: qs, R => let m := inverseCap qs R; m + m/(q-1)

theorem inverse_cap (qs : List ℕ) (S : Finset ℕ) (R : ℕ)
    (pr : ∀ q ∈ qs, 2 ≤ q)
    (cap : ∀ T ⊆ S, (∀ q ∈ qs, misses T q) → T.card ≤ R) :
    S.card ≤ inverseCap qs R := by
  induction qs generalizing S with
  | nil => exact cap S Subset.rfl (by simp)
  | cons q qs ih =>
    have hq : 2 ≤ q := pr q (by simp)
    have hp : (0:ℚ) < q := by exact_mod_cast (show 0<q by omega)
    obtain ⟨U,hu,⟨c,hc,hm⟩,hs⟩ := thin_one S (show 0 < q by omega)
    have ht : U.card ≤ inverseCap qs R := by
      apply ih U (fun r hr => pr r (List.mem_cons_of_mem _ hr))
      intro T hT htail
      apply cap T (hT.trans hu)
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨c,hc,fun n hn => hm n (hT hn)⟩
      · exact htail r hr
    let m := inverseCap qs R
    have hm' : (U.card:ℚ) ≤ m := by exact_mod_cast ht
    have hs' := hs.trans hm'
    rw [mul_sub,mul_one,mul_one_div] at hs'
    have divlower : (S.card:ℚ) - m ≤ S.card/(q:ℚ) := by linarith
    have prod := (le_div_iff₀ hp).mp divlower
    have scaled : S.card*(q-1) ≤ m*q := by
      have cast : (S.card:ℚ)*((q:ℚ)-1) ≤ (m:ℚ)*q := by nlinarith
      exact_mod_cast (show (S.card:ℚ)*((q-1:ℕ):ℚ) ≤ (m:ℚ)*q by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; simpa using cast)
    change S.card ≤ m+m/(q-1)
    by_cases small : S.card ≤ m
    · exact small.trans (Nat.le_add_right _ _)
    have pos : 0 < q-1 := by omega
    have rem : (S.card-m)*(q-1) ≤ m := by
      have eq1 : (S.card-m)*(q-1) + m*(q-1) = S.card*(q-1) := by
        rw [←Nat.add_mul, Nat.sub_add_cancel (by omega : m ≤ S.card)]
      have eq2 : m*(q-1)+m = m*q := by
        rw [←Nat.mul_succ]; congr 1; omega
      omega
    have := (Nat.le_div_iff_mul_le pos).mpr rem
    omega

theorem large_moduli (qs : List ℕ) (R : ℕ) (h : ∀ q ∈ qs, R+1 < q) :
    inverseCap qs R = R := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    rw [inverseCap,ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp [Nat.div_eq_of_lt (by omega : R < q-1)]

end BudgetEntierAdmissible687
#print axioms BudgetEntierAdmissible687.inverse_cap
#print axioms BudgetEntierAdmissible687.large_moduli
