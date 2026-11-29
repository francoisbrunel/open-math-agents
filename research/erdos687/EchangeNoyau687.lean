import Mathlib.Tactic

namespace EchangeNoyau687
open Finset

/-- The score of a site set depends only on its cardinality and the
union of its actual assigned prime owners. At its maximum, adding or
removing any sites simultaneously gives a two-sided exchange inequality. -/
theorem exchange (U : Finset ℕ) (hits : ℕ → Finset ℕ) (v : ℕ → ℚ)
    (pos : ∀ p, 0 < v p) :
    ∃ S ⊆ U, ∀ Q ⊆ U,
      (Q.card : ℚ)*(∏ p ∈ Q.biUnion hits \ S.biUnion hits, v p) ≤
      S.card*(∏ p ∈ S.biUnion hits \ Q.biUnion hits, v p) := by
  classical
  let score (S : Finset ℕ) : ℚ := S.card*∏ p ∈ S.biUnion hits, v p
  obtain ⟨S,hS,maximal⟩ := U.powerset.exists_max_image score ⟨∅, by simp⟩
  refine ⟨S,mem_powerset.mp hS,?_⟩
  intro Q hQ
  have cmp := maximal Q (mem_powerset.mpr hQ)
  let X := Q.biUnion hits
  let Y := S.biUnion hits
  change (Q.card:ℚ)*(∏ p ∈ X, v p) ≤ S.card*(∏ p ∈ Y, v p) at cmp
  rw [←prod_inter_mul_prod_sdiff X Y v,←prod_inter_mul_prod_sdiff Y X v,inter_comm Y X] at cmp
  have hp : 0 < ∏ p ∈ X ∩ Y, v p := prod_pos fun p _ => pos p
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa [mul_comm,mul_assoc,mul_left_comm] using cmp)

/-- Every group of points outside the same maximizing set must have
enough previously absent owners between them. -/
theorem outside (U S : Finset ℕ) (hits : ℕ → Finset ℕ) (v : ℕ → ℚ)
    (sub : S ⊆ U)
    (bound : ∀ Q ⊆ U,
      (Q.card : ℚ)*(∏ p ∈ Q.biUnion hits \ S.biUnion hits, v p) ≤
      S.card*(∏ p ∈ S.biUnion hits \ Q.biUnion hits, v p))
    (Z : Finset ℕ) (within : Z ⊆ U) (apart : Disjoint S Z) :
    ((S.card:ℚ)+Z.card)*(∏ p ∈ Z.biUnion hits \ S.biUnion hits, v p) ≤ S.card := by
  have h := bound (S ∪ Z) (union_subset sub within)
  have join : (S ∪ Z).biUnion hits = S.biUnion hits ∪ Z.biUnion hits := union_biUnion
  rw [join,card_union_of_disjoint apart,Nat.cast_add] at h
  have left : (S.biUnion hits ∪ Z.biUnion hits) \ S.biUnion hits =
      Z.biUnion hits \ S.biUnion hits := by ext p; simp; tauto
  have right : S.biUnion hits \ (S.biUnion hits ∪ Z.biUnion hits) = ∅ :=
    sdiff_eq_empty_iff_subset.mpr subset_union_left
  simpa only [left,right,prod_empty,mul_one] using h

/-- All points with the same owner signature outside F enter together.
The strict threshold allows an entire new group of owners to be forced
without enumerating possible maximizing sets. -/
theorem force (U S F D Z : Finset ℕ) (hits : ℕ → Finset ℕ) (v : ℕ → ℚ)
    (pos : ∀ p, 0 ≤ v p) (hi : ∀ p, v p ≤ 1)
    (known : F ⊆ S.biUnion hits) (within : Z ⊆ U)
    (same : ∀ n ∈ Z, hits n \ F = D)
    (out : ∀ A ⊆ U, Disjoint S A →
      ((S.card:ℚ)+A.card)*(∏ p ∈ A.biUnion hits \ S.biUnion hits, v p) ≤ S.card)
    (M : ℚ) (cap : (S.card:ℚ) ≤ M)
    (test : M < (M+Z.card)*(∏ p ∈ D, v p)) : Z ⊆ S := by
  classical
  let C := S.biUnion hits
  have closed (n : ℕ) (hn : n ∈ U) (hc : hits n ⊆ C) : n ∈ S := by
    by_contra absent
    have h := out {n} (singleton_subset_iff.mpr hn) (disjoint_singleton_right.mpr absent)
    have empty : hits n \ S.biUnion hits = ∅ := sdiff_eq_empty_iff_subset.mpr hc
    simp [empty] at h
    norm_num at h
  by_cases shared : ∃ n ∈ Z, n ∈ S
  · obtain ⟨n,hn,hs⟩ := shared
    have sub : D ⊆ C := by
      rw [←same n hn]
      intro p hp
      exact mem_biUnion.mpr ⟨n,hs,(mem_sdiff.mp hp).1⟩
    intro m hm
    apply closed m (within hm)
    intro p hp
    by_cases hF : p ∈ F
    · exact known hF
    · apply sub
      rw [←same m hm]
      exact mem_sdiff.mpr ⟨hp,hF⟩
  · have dis : Disjoint S Z := disjoint_left.mpr fun _ hs hz => shared ⟨_,hz,hs⟩
    have sub : Z.biUnion hits \ S.biUnion hits ⊆ D := by
      intro p hp
      obtain ⟨owned,missing⟩ := mem_sdiff.mp hp
      obtain ⟨n,hn,hit⟩ := mem_biUnion.mp owned
      rw [←same n hn]
      exact mem_sdiff.mpr ⟨hit,fun h => missing (known h)⟩
    have small := prod_le_prod_of_subset_of_le_one₀ sub (fun p _ => pos p) (fun p _ _ => hi p)
    have bound := (mul_le_mul_of_nonneg_left small
      (show 0 ≤ (S.card:ℚ)+Z.card by positivity)).trans (out Z within dis)
    have one : (∏ p ∈ D, v p) ≤ 1 := prod_le_one₀ (fun p _ => pos p) (fun p _ => hi p)
    exfalso
    nlinarith only [test,bound,mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr one)]

end EchangeNoyau687
#print axioms EchangeNoyau687.exchange
#print axioms EchangeNoyau687.outside
#print axioms EchangeNoyau687.force
