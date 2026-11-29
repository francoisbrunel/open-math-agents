import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ModEq

namespace BaseDeResidus687
open Finset Submodule

/-- A single subset of sites tests the vanishing of every linear observable. -/
theorem linear_tests {ι : Type*} [Fintype ι] (S : Finset ℕ) (v : ℕ → ι → ℚ) :
    ∃ T ⊆ S, T.card ≤ Fintype.card ι ∧ ∀ L : (ι → ℚ) →ₗ[ℚ] ℚ,
      (∀ n ∈ T, L (v n) = 0) → ∀ n ∈ S, L (v n) = 0 := by
  classical
  let s := v '' (S : Set ℕ)
  obtain ⟨f,hf,hspan⟩ := exists_fun_fin_finrank_span_eq ℚ s
  choose site member value using hf
  refine ⟨univ.image site, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    exact member j
  · calc
      _ ≤ univ.card := card_image_le
      _ = Module.finrank ℚ (span ℚ s) := by simp
      _ ≤ Module.finrank ℚ (ι → ℚ) := Submodule.finrank_le _
      _ = _ := Module.finrank_pi ℚ
  · intro L test n hn
    have sub : span ℚ (Set.range f) ≤ LinearMap.ker L := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change L (f j) = 0
      rw [← value j]
      exact test _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    rw [hspan.1] at sub
    exact sub (subset_span (show v n ∈ s from ⟨n,hn,rfl⟩))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def feature (p : ι → ℕ) (n : ℕ) (t : Finset ι) : ℚ :=
  ∏ j ∈ t, ((n % p j : ℕ) : ℚ)

noncomputable def evaluate (p a : ι → ℕ) : (Finset ι → ℚ) →ₗ[ℚ] ℚ :=
  ∑ t : Finset ι, (∏ j ∈ tᶜ, -((a j % p j : ℕ) : ℚ)) • LinearMap.proj t

theorem evaluate_feature (p a : ι → ℕ) (n : ℕ) :
    evaluate p a (feature p n) = 0 ↔ ∃ j, n ≡ a j [MOD p j] := by
  classical
  have eq : evaluate p a (feature p n) =
      ∏ j, (((n % p j : ℕ) : ℚ) + -((a j % p j : ℕ) : ℚ)) := by
    rw [Fintype.prod_add]
    simp [evaluate,feature,LinearMap.sum_apply,mul_comm]
  rw [eq]
  simp [← sub_eq_add_neg, Finset.prod_eq_zero_iff, sub_eq_zero, Nat.ModEq]

/-- For k freely chosen prime rows, at most 2^k sites preserve *every*
completion of a finite target, including an arbitrary fixed exterior. -/
theorem simultaneous_core (p : ι → ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, T.card ≤ 2 ^ Fintype.card ι ∧ ∀ a : ι → ℕ,
      (∀ n ∈ T, ∃ j, n ≡ a j [MOD p j]) ↔
      (∀ n ∈ S, ∃ j, n ≡ a j [MOD p j]) := by
  obtain ⟨T,sub,size,linear⟩ := linear_tests S (feature p)
  refine ⟨T,sub,by simpa using size,?_⟩
  intro a
  constructor
  · intro covered n hn
    apply (evaluate_feature p a n).mp
    exact linear (evaluate p a) (fun m hm => (evaluate_feature p a m).mpr (covered m hm)) n hn
  · exact fun h n hn => h n (sub hn)

/-- The same fixed set tests every assignment even after an adversary exempts
any r sites. If a profile misses at most r test sites, these are all its misses. -/
theorem core_with_exemptions (p : ι → ℕ) (r : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, T.card ≤ (r+1)*2^Fintype.card ι ∧
      ∀ (a : ι → ℕ) (D : Finset ℕ), D.card ≤ r →
        (∀ n ∈ T, n ∉ D → ∃ j, n ≡ a j [MOD p j]) →
        ∀ n ∈ S, n ∉ D → ∃ j, n ≡ a j [MOD p j] := by
  classical
  induction r generalizing S with
  | zero =>
    obtain ⟨T,sub,sz,ht⟩ := simultaneous_core p S
    refine ⟨T,sub,by simpa using sz,?_⟩
    intro a D hd h n hn _
    have empty := card_eq_zero.mp (by omega : D.card = 0)
    exact (ht a).mp (fun m hm => h m hm (by simp [empty])) n hn
  | succ r ih =>
    obtain ⟨B,bs,bsize,hb⟩ := simultaneous_core p S
    obtain ⟨T,ts,tsize,ht⟩ := ih (S \ B)
    refine ⟨B ∪ T,union_subset bs (ts.trans sdiff_subset),?_,?_⟩
    · exact (card_union_le ..).trans ((Nat.add_le_add bsize tsize).trans
        (by simp only [Nat.add_mul, Nat.one_mul]; omega))
    · intro a D hd h n hn out
      by_cases good : ∀ m ∈ B, ∃ j, m ≡ a j [MOD p j]
      · exact (hb a).mp good n hn
      push Not at good
      obtain ⟨m,hm,bad⟩ := good
      have inside : m ∈ D := by
        by_contra no
        obtain ⟨j,hit⟩ := h m (mem_union_left _ hm) no
        exact bad j hit
      by_cases nb : n ∈ B
      · exact h n (mem_union_left _ nb) out
      apply ht a (D.erase m) (by rw [card_erase_of_mem inside]; omega) ?_
        n (mem_sdiff.mpr ⟨hn,nb⟩) (fun he => out (mem_of_mem_erase he))
      intro v hv he
      apply h v (mem_union_right _ hv)
      intro hdv
      apply he
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (ts hv)).2 (eq.symm ▸ hm),hdv⟩

end BaseDeResidus687
#print axioms BaseDeResidus687.linear_tests
#print axioms BaseDeResidus687.evaluate_feature
#print axioms BaseDeResidus687.simultaneous_core
#print axioms BaseDeResidus687.core_with_exemptions
