import PetitesFibres687

namespace CapaciteBandes687

private theorem last_two {T : Finset ℕ} {p a b : ℕ} (cop : Nat.Coprime 2 p)
    (bounds : ∀ n ∈ T, 6*p ≤ n ∧ n < 8*p)
    (early : ∀ n ∈ T, n%2 ≠ b%2)
    (row : ∀ n ∈ T, n%p = a%p) : T.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  have U := bounds u hu
  have V := bounds v hv
  have parity : u ≡ v [MOD 2] := by
    have := early u hu
    have := early v hv
    change u%2 = v%2
    omega
  have full := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨parity,show u ≡ v [MOD p] from (row u hu).trans (row v hv).symm⟩
  have shifted : (6*p)+(u-6*p) ≡ (6*p)+(v-6*p) [MOD 2*p] := by
    rwa [show 6*p+(u-6*p) = u by omega,show 6*p+(v-6*p) = v by omega]
  have same := (Nat.ModEq.add_left_cancel' (6*p) shifted).eq_of_lt_of_lt
    (by omega) (by omega)
  omega

theorem three_bound {S : Finset ℕ} {p a b c : ℕ} (cop2 : Nat.Coprime 2 p)
    (cop6 : Nat.Coprime 6 p) (short : ∀ n ∈ S, n < 8*p)
    (early : ∀ n ∈ S, n%2 ≠ b%2 ∧ n%3 ≠ c%3)
    (row : ∀ n ∈ S, n%p = a%p) : S.card ≤ 3 := by
  classical
  let A := S.filter (fun n => n < 6*p)
  have sub : A ⊆ S := Finset.filter_subset _ _
  have small : A.card ≤ 2 := PetitesFibres687.pair_bound cop6
    (fun _ hn => (Finset.mem_filter.mp hn).2)
    (fun n hn => early n (sub hn)) (fun n hn => row n (sub hn))
  have rest : (S \ A).card ≤ 1 := by
    apply last_two cop2 _ (fun n hn => (early n (Finset.mem_sdiff.mp hn).1).1)
      (fun n hn => row n (Finset.mem_sdiff.mp hn).1)
    intro n hn
    obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp hn
    exact ⟨le_of_not_gt (fun h => ha (Finset.mem_filter.mpr ⟨hs,h⟩)),short n hs⟩
  rw [Finset.card_sdiff_of_subset sub] at rest
  have := Finset.card_le_card sub
  omega

/-- Each fresh prime pays at most one unit at each diameter threshold. -/
theorem thresholds {S P : Finset ℕ} {J b c : ℕ}
    (rangeS : ∀ n ∈ S, n < J) (early : ∀ n ∈ S, n%2 ≠ b%2 ∧ n%3 ≠ c%3)
    (cops : ∀ p ∈ P, Nat.Coprime 2 p ∧ Nat.Coprime 6 p)
    (short : ∀ p ∈ P, J ≤ 8*p) (close : Extension687.Completes S P) :
    S.card ≤ ∑ p ∈ P, (1 + (if 2*p < J then 1 else 0) + (if 6*p < J then 1 else 0)) := by
  classical
  obtain ⟨a,ha⟩ := close
  let F (p : ℕ) := S.filter (fun n => n%p = a p%p)
  have sub : S ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨p,hp,hit⟩ := ha n hn
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hn,hit⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p hp
  have bound (n) (h : n ∈ F p) : n < J := rangeS n (Finset.mem_filter.mp h).1
  have avoid (n) (h : n ∈ F p) : n%2 ≠ b%2 ∧ n%3 ≠ c%3 := early n (Finset.mem_filter.mp h).1
  have hit (n) (h : n ∈ F p) : n%p = a p%p := (Finset.mem_filter.mp h).2
  by_cases h2 : 2*p < J
  · by_cases h6 : 6*p < J
    · simpa [h2,h6] using three_bound (cops p hp).1 (cops p hp).2
        (fun n hn => (bound n hn).trans_le (short p hp)) avoid hit
    · simpa [h2,h6] using PetitesFibres687.pair_bound (cops p hp).2
        (fun n hn => (bound n hn).trans_le (by omega)) avoid hit
  · have h6 : ¬6*p < J := by omega
    simpa [h2,h6] using PetitesFibres687.singleton_bound (cops p hp).1
      (fun n hn => (bound n hn).trans_le (by omega)) (fun n hn => (avoid n hn).1) hit

end CapaciteBandes687

#print axioms CapaciteBandes687.three_bound
#print axioms CapaciteBandes687.thresholds
