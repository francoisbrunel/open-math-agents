import BorneNative687

namespace LignesPuissances687
open Filter Transfert687 Progressions687 CribleTransfert687
open OAI.Erdos970.NumberTheoryLean
open scoped BigOperators

theorem index_bound {z N p d : ℕ} (hp : p.Prime)
    (cop : ∀ q, q.Prime → q ≠ p → d.Coprime q) (a : ℕ → ℕ) (r : ℕ) :
    ∃ b₀ b₁ : ℕ → ℕ,
      ((survivors z N a).filter fun n => n%d=r%d).card ≤
      (siftedIndices z (N/d+1) b₀).card + (siftedIndices z (N/d+1) b₁).card := by
  classical
  let t (q : ℕ) := if h : d.Coprime q then (Nat.chineseRemainder h r (a q)).val else 0
  let b (e q : ℕ) := if q=p then e else t q / d
  refine ⟨b 0,b 1,?_⟩
  refine le_trans ?_ (Finset.card_union_le (siftedIndices z (N/d+1) (b 0)) (siftedIndices z (N/d+1) (b 1)))
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n/d)
  · intro n hn
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi,avoid⟩ := Finset.mem_filter.mp hs
    have fits : n/d ∈ Finset.range (N/d+1) := Finset.mem_range.mpr <|
      Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hi).2)
    have embed (e : ℕ) (ep : (n/d)%p ≠ e%p) : n/d ∈ siftedIndices z (N/d+1) (b e) := by
      refine Finset.mem_filter.mpr ⟨fits,?_⟩
      intro q hq
      by_cases eq : q=p
      · subst q
        simpa [b] using ep
      · intro hit
        have co := cop q (Nat.mem_primesLE.mp hq).2 eq
        have crt : t q ≡ r [MOD d] ∧ t q ≡ a q [MOD q] := by
          dsimp only [t]
          rw [dif_pos co]
          exact (Nat.chineseRemainder co r (a q)).property
        have idx : n/d ≡ t q/d [MOD q] := by simpa [Nat.ModEq,b,eq] using hit
        have same : n ≡ t q [MOD q] := calc
          n = n%d+d*(n/d) := (Nat.mod_add_div _ _).symm
          _ ≡ n%d+d*(t q/d) [MOD q] := (idx.mul_left d).add_left (n%d)
          _ = t q := by rw [hr.trans crt.1.symm,Nat.mod_add_div]
        exact avoid q hq (same.trans crt.2)
    by_cases zero : (n/d)%p=0
    · exact Finset.mem_union_right _ (embed 1 (by simp [zero,Nat.mod_eq_of_lt hp.one_lt]))
    · exact Finset.mem_union_left _ (embed 0 (by simpa using zero))
  · intro n hn m hm eq
    have rem := (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
    calc n = n%d+d*(n/d) := (Nat.mod_add_div _ _).symm
         _ = m%d+d*(m/d) := by rw [rem,show n/d=m/d from eq]
         _ = _ := Nat.mod_add_div _ _

theorem square_bound {z p d : ℕ} (hz : 1024 ≤ z) (hp : p.Prime) (hd : 0 < d)
    (cop : ∀ q, q.Prime → q ≠ p → d.Coprime q) (pz : d ≤ z)
    (a : ℕ → ℕ) (r : ℕ) :
    (((survivors z (z^2) a).filter fun n => n%d=r%d).card:ℝ) ≤
      68*(z:ℝ)^2/Real.log z/d := by
  let J := z^2/d+1
  have lo : z ≤ J := by
    have h : z ≤ z^2/d := (Nat.le_div_iff_mul_le hd).2 (by simpa [pow_two] using Nat.mul_le_mul_left z pz)
    dsimp [J]; omega
  have up : J ≤ z^2+1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have root : Nat.nthRoot 8 J ≤ z := by
    apply Nat.le_of_lt_succ
    apply (Nat.nthRoot_lt_iff (by decide : 8 ≠ 0)).2
    calc J ≤ z^2+1 := up
         _ < (z+1)^2 := by nlinarith
         _ ≤ (z+1)^8 := pow_le_pow_right₀ (by omega) (by decide)
  have lp : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have jl := Real.log_le_log (by positivity : 0 < (z:ℝ)) (show (z:ℝ) ≤ J by exact_mod_cast lo)
  have sieve (b : ℕ → ℕ) : ((siftedIndices z J b).card : ℝ) ≤ 17*((J:ℝ)/Real.log J) := by
    rw [index_eq_cutoff]
    simpa only [mul_div_assoc] using SquarefreeHarmonic.cutoffSurvivors_le_seventeen J z b (by omega) root
  have pp : 0 < (d:ℝ) := by exact_mod_cast hd
  have pN : d ≤ z^2 := pz.trans (by nlinarith)
  have one : 1 ≤ (z:ℝ)^2/d := (le_div_iff₀ pp).mpr (by simpa using (show (d:ℝ) ≤ (z:ℝ)^2 by exact_mod_cast pN))
  have ju : (J:ℝ) ≤ 2*((z:ℝ)^2/d) := by
    have h : (J:ℝ) ≤ (z:ℝ)^2/d+1 := by
      have cast : ((z^2:ℕ):ℝ) = (z:ℝ)^2 := by norm_cast
      change ((z^2/d+1:ℕ):ℝ) ≤ _
      rw [Nat.cast_add,Nat.cast_one,← cast]
      exact add_le_add (Nat.cast_div_le (α := ℝ) (m := z^2) (n := d)) (le_refl (1:ℝ))
    linarith
  obtain ⟨b₀,b₁,h⟩ := index_bound (z := z) (N := z^2) hp cop a r
  calc
    _ ≤ ((siftedIndices z J b₀).card:ℝ)+(siftedIndices z J b₁).card := by exact_mod_cast h
    _ ≤ 34*((J:ℝ)/Real.log J) := by linarith only [sieve b₀,sieve b₁]
    _ ≤ 34*(2*((z:ℝ)^2/d)/Real.log z) := by gcongr
    _ = _ := by ring

theorem prime_power {z p j : ℕ} (hz : 1024 ≤ z) (pr : p.Prime) (small : p^j ≤ z)
    (a : ℕ → ℕ) (r : ℕ) :
    (((survivors z (z^2) a).filter fun n => n%(p^j)=r%(p^j)).card:ℝ) ≤
      68*(z:ℝ)^2/Real.log z/((p^j:ℕ):ℝ) := by
  apply square_bound hz pr (pow_pos pr.pos j) _ small
  intro q hq ne
  exact ((Nat.coprime_primes pr hq).mpr (Ne.symm ne)).pow_left j

theorem log_budget {z : ℕ} (hz : 1024 ≤ z) (a : ℕ → ℕ) (b : ℕ)
    (T : Finset (ℕ × ℕ)) (allowed : ∀ t ∈ T, t.1.Prime ∧ t.1^t.2 ≤ z) :
    (∑ n ∈ survivors z (z^2) a, ∑ t ∈ T,
      if n%(t.1^t.2)=b%(t.1^t.2) then Real.log t.1 else 0) ≤
    (68*(z:ℝ)^2/Real.log z)*(∑ t ∈ T, Real.log t.1/((t.1^t.2:ℕ):ℝ)) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨pr,small⟩ := allowed t ht
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (prime_power hz pr small a b)
    (Real.log_nonneg (by exact_mod_cast pr.one_lt.le))).trans_eq
  ring

end LignesPuissances687
#print axioms LignesPuissances687.index_bound
#print axioms LignesPuissances687.prime_power
#print axioms LignesPuissances687.log_budget
