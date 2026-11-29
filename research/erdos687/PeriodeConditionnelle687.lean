import ConditionnementRangs687
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic

namespace PeriodeConditionnelle687
open Finset

/-- Over one period all tail vectors occur while every fixed head row
misses. The interval starts at 1, as in the catalogue. -/
theorem project (P T : Finset ℕ) (b a : ℕ → ℕ) (pr : ∀ p ∈ P, p.Prime) :
    ∃ n ∈ Icc 1 (∏ p ∈ P, p), (∀ p ∈ P ∩ T, n%p ≠ b p%p) ∧
      ∀ p ∈ P \ T, n%p=a p%p := by
  classical
  let r (p : ℕ) := if p∈T then b p+1 else a p
  let W := ∏ p ∈ P, p
  have nz : ∀ p ∈ P, p≠0 := fun p hp => (pr p hp).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq ne => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne
  let t := Nat.chineseRemainderOfFinset r id P nz cop
  have small : (t:ℕ)<W := Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop
  let n := if (t:ℕ)=0 then W else t.val
  have same (p : ℕ) (hp : p ∈ P) : n ≡ r p [MOD p] := by
    have key := t.2 p hp
    by_cases h : (t:ℕ)=0
    · have div : p ∣ W := dvd_prod_of_mem (fun u => u) hp
      have eq : n ≡ 0 [MOD p] := by simpa [n,h] using Nat.modEq_zero_iff_dvd.mpr div
      exact eq.trans (by simpa [h] using key)
    · simpa [n,h] using key
  refine ⟨n,mem_Icc.mpr ?_,?_,?_⟩
  · dsimp only [n]
    split_ifs <;> omega
  · intro p hp no
    obtain ⟨hp,ht⟩ := mem_inter.mp hp
    have next : n ≡ b p+1 [MOD p] := by simpa [r,ht] using same p hp
    have gap := (Nat.modEq_iff_dvd' (Nat.le_succ (b p))).mp
      ((show n ≡ b p [MOD p] from no).symm.trans next)
    exact (pr p hp).not_dvd_one (by simpa using gap)
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
    change n ≡ a p [MOD p]
    simpa only [r,if_neg ht] using same p hp

theorem obstruction (P T : Finset ℕ) (b : ℕ → ℕ) (pr : ∀ p ∈ P, p.Prime)
    (light : (∑ p ∈ P \ T, (1:ℚ)/p)<1) :
    ¬∃ w : ℕ → ℕ → ℚ, (∀ p ∈ P \ T, ∑ r ∈ range p, w p r = 1) ∧
      ∀ n ∈ Icc 1 (∏ p ∈ P, p), (∀ p ∈ P ∩ T, n%p≠b p%p) →
        (1:ℚ) ≤ ∑ p ∈ P \ T, w p (n%p) := by
  classical
  rintro ⟨w,norm,covered⟩
  let S := (Icc 1 (∏ p ∈ P, p)).filter (fun n => ∀ p ∈ P ∩ T, n%p≠b p%p)
  apply light.not_ge (ConditionnementRangs687.all_sites_force (P \ T) w S norm
    (fun p hp => (pr p (mem_sdiff.mp hp).1).pos) ?_ ?_)
  · intro a
    obtain ⟨n,hn,miss,coords⟩ := project P T b a pr
    exact ⟨n,mem_filter.mpr ⟨hn,miss⟩,coords⟩
  · intro n hn
    exact covered n (mem_filter.mp hn).1 (mem_filter.mp hn).2

end PeriodeConditionnelle687
#print axioms PeriodeConditionnelle687.obstruction
