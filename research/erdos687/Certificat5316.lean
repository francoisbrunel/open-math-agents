import Donnees5316

namespace Certificat5316
open Finset

private theorem filter_count (l : List ℕ) (p r : ℕ) :
    (l.filter (fun n => n%p == r)).length=(l.map (· % p)).count r := by
  induction l with
  | nil => simp
  | cons n l ih => by_cases e : n%p=r <;> simp [e,ih]

private theorem obstruction (W primes : List ℕ) (b : ℕ → ℕ) (early : ℕ → Bool)
    (H : ℕ) (a : ℕ → ℕ)
    (good : W.all (fun n => decide (1≤n ∧ n≤H) && !(early n)) = true)
    (rows : ∀ p ∈ primes, ∀ r, (W.map (· % p)).count r ≤ b p)
    (budget : (∑ p ∈ primes.toFinset, b p) < W.toFinset.card) :
    ¬∀ n ∈ Icc 1 H, early n = true ∨ ∃ p ∈ primes, n%p=a p%p := by
  intro full
  let P := primes.toFinset
  let F (p : ℕ) := (W.filter (fun n => n%p == a p%p)).toFinset
  have sub : W.toFinset ⊆ P.biUnion F := by
    intro n hn
    have nl := List.mem_toFinset.mp hn
    have hn' : (decide (1≤n ∧ n≤H) && !(early n)) = true := List.all_eq_true.mp good n nl
    have inside : 1≤n ∧ n≤H := of_decide_eq_true (Bool.and_eq_true_iff.mp hn').1
    have free := (Bool.and_eq_true_iff.mp hn').2
    rcases full n (mem_Icc.mpr inside) with hit | ⟨p,hp,hit⟩
    · simp [hit] at free
    · exact mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨nl,beq_iff_eq.mpr hit⟩)⟩
  have upper : W.toFinset.card ≤ ∑ p ∈ P, b p :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun p hp => by
      refine (List.toFinset_card_le (W.filter (fun n => n%p == a p%p))).trans ?_
      rw [filter_count]
      exact rows p (List.mem_toFinset.mp hp) _))
  exact budget.not_ge upper

theorem no_completion (a : ℕ → ℕ) :
    ¬∀ n ∈ Icc 1 5316, Partition5247.early.any (Partition5247.hits n) = true ∨
      ∃ p ∈ Enumeration1223.late, n%p=a p%p :=
  obstruction witnesses Enumeration1223.late bound _ 5316 a valid
    (fun _ hp r => row_count hp r) (by rw [cost,size]; decide)

theorem fixed_prefix (a : ℕ → ℕ)
    (fixed : ∀ u ∈ Partition5247.early, a u.1 % u.1=u.2) :
    ¬∀ n ∈ Icc 1 5316, ∃ p ≤ 1223, p.Prime ∧ n%p=a p%p := by
  intro full
  apply no_completion a
  intro n hn
  obtain ⟨p,hx,prime,hit⟩ := full n hn
  by_cases small : p ≤ 617
  · left
    have ep : p ∈ (Partition5247.early.map Prod.fst).toFinset := by
      rw [Partition5247.labels.1]
      exact Nat.mem_primesLE.mpr ⟨small,prime⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ep)
    exact List.any_eq_true.mpr ⟨u,hu,beq_iff_eq.mpr (hit.trans (fixed u hu))⟩
  · right
    refine ⟨p,?_,hit⟩
    apply List.mem_toFinset.mp
    rw [Enumeration1223.late_labels]
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hx,prime⟩,fun he => small (Nat.mem_primesLE.mp he).1⟩

end Certificat5316
#print axioms Certificat5316.no_completion
#print axioms Certificat5316.fixed_prefix
