import PrefixeMaximum687
import TrancheRiche687

namespace ListesDenses687
open Finset PrefixePrescrit687 Filter

noncomputable def mass (x : ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ x.primesLE, ((F p).card:ℝ)/p

noncomputable def volume (x : ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∏ p ∈ x.primesLE, (1-((F p).card:ℝ)/p)

theorem translate (x K : ℕ) (F : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (room : (∑ p ∈ x.primesLE, (F p).card*(K/p+1)) < K+1) :
    ∃ t ≤ K, ∀ p ∈ x.primesLE, ∀ r ∈ F p, ¬ r+t ≡ a p [MOD p] := by
  classical
  let bad (p : ℕ) := (F p).biUnion fun r => TrancheRiche687.row r 1 K p (a p)
  have bound (p : ℕ) : (bad p).card ≤ (F p).card*(K/p+1) := by
    calc
      _ ≤ ∑ r ∈ F p, (TrancheRiche687.row r 1 K p (a p)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ F p, (K/p+1) := sum_le_sum fun r _ =>
        TrancheRiche687.row_capacity r 1 K p (a p) (by simp)
      _ = _ := by simp
  have size : (x.primesLE.biUnion bad).card < (range (K+1)).card := by
    rw [card_range]
    exact (card_biUnion_le.trans (sum_le_sum (fun p _ => bound p))).trans_lt room
  obtain ⟨t,ht,out⟩ := not_subset.mp (fun h => size.not_ge (card_le_card h))
  refine ⟨t,by simpa using mem_range.mp ht,?_⟩
  intro p hp r hr hit
  exact out (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨ht,by simpa using hit⟩⟩⟩)

theorem normalized_maximum (x K : ℕ) (F : ℕ → Finset ℕ)
    (room : (∑ p ∈ x.primesLE, (F p).card*(K/p+1)) < K+1) :
    ∃ b : ℕ → ℕ, (∀ p ∈ x.primesLE, b p % p ∉ F p) ∧ Covers x (Erdos687.Y x-K) b := by
  obtain ⟨a,cov⟩ := Extension687.optimal_cover x
  obtain ⟨t,ht,avoid⟩ := translate x K F a room
  let b (p : ℕ) := a p+p-(t%p)
  have shift (p : ℕ) (prime : p.Prime) : t+b p ≡ a p [MOD p] := by
    have eq : t%p+b p=a p+p := by have := Nat.mod_lt t prime.pos; dsimp [b]; omega
    have h : t ≡ t%p [MOD p] := by simp [Nat.ModEq]
    simpa only [eq,Nat.ModEq,Nat.add_mod_right] using h.add_right (b p)
  refine ⟨b,?_,?_⟩
  · intro p hp banned
    have h : b p % p ≡ b p [MOD p] := by simp [Nat.ModEq]
    have hit := shift p (Nat.mem_primesLE.mp hp).2
    exact avoid p hp _ banned ((h.add_right t).trans (by simpa [Nat.add_comm] using hit))
  · intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    obtain ⟨p,hx,hp,hit⟩ := cov (t+n) (mem_Icc.mpr ⟨by omega,by omega⟩)
    exact ⟨p,hx,hp,(hit.trans (shift p hp).symm).add_left_cancel' t⟩

theorem count_bound (x K : ℕ) (F : ℕ → Finset ℕ) :
    ((∑ p ∈ x.primesLE, (F p).card*(K/p+1) : ℕ):ℝ) ≤ (K+x:ℝ)*mass x F := by
  push_cast
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hp
  have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
  have div : (↑(K/p):ℝ)*p ≤ K := by exact_mod_cast Nat.div_mul_le_self K p
  have lin : ((↑(K/p):ℝ)+1)*p ≤ K+x := by
    have le : (p:ℝ)≤x := by exact_mod_cast px
    linarith
  rw [mul_div_assoc',le_div_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left lin (show (0:ℝ)≤(F p).card by positivity)]

theorem mass_le_neg_log (x : ℕ) (F : ℕ → Finset ℕ)
    (proper : ∀ p ∈ x.primesLE, (F p).card < p) : mass x F ≤ -Real.log (volume x F) := by
  let f (p : ℕ) : ℝ := 1-((F p).card:ℝ)/p
  have pos (p : ℕ) (hp : p∈x.primesLE) : 0<f p := by
    have prime := (Nat.mem_primesLE.mp hp).2
    have nz : (0:ℝ)<p := by exact_mod_cast prime.pos
    exact sub_pos.mpr ((div_lt_one nz).mpr (by exact_mod_cast proper p hp))
  change _ ≤ -Real.log (∏ p ∈ x.primesLE, f p)
  rw [Real.log_prod (fun p hp => (pos p hp).ne'),←sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  have h := Real.log_le_sub_one_of_pos (pos p hp)
  dsimp [f] at h ⊢
  linarith

theorem near_maximum (F : ℕ → ℕ → Finset ℕ) (c : ℝ) (threshold : Real.exp (-1)<c)
    (proper : ∀ᶠ x in atTop, ∀ p ∈ x.primesLE, ((F x) p).card<p)
    (density : ∀ᶠ x in atTop, c ≤ volume x (F x)) (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ x in atTop, ∃ H : ℕ, ∃ b : ℕ → ℕ, (1-ε)*(Erdos687.Y x:ℝ) ≤ H ∧
      (∀ p ∈ x.primesLE, b p%p ∉ F x p) ∧ Covers x H b := by
  have cp := (Real.exp_pos (-1)).trans threshold
  have logc : -1 < Real.log c := (Real.lt_log_iff_exp_lt cp).mpr threshold
  obtain ⟨M,hM⟩ := exists_nat_gt ((-Real.log c)/(1+Real.log c))
  have mult : ((M:ℝ)+1)*(-Real.log c) ≤ M := by
    have h := (div_lt_iff₀ (by linarith : 0<1+Real.log c)).mp hM
    linarith
  filter_upwards [proper,density,Croissance687.superlinear.eventually_ge_atTop ((M:ℝ)/ε),
    eventually_ge_atTop (1:ℕ)] with x fine dense growth positive
  have xp : (0:ℝ)<x := by exact_mod_cast positive
  have limit : mass x (F x) ≤ -Real.log c := (mass_le_neg_log x (F x) fine).trans
    (neg_le_neg (Real.log_le_log cp dense))
  have room : (∑ p ∈ x.primesLE, (F x p).card*(M*x/p+1)) < M*x+1 := by
    apply Nat.lt_succ_of_le
    have h := count_bound x (M*x) (F x)
    push_cast at h
    have h1 := mul_le_mul_of_nonneg_left limit (show (0:ℝ)≤ M*x+x by positivity)
    have h2 := mul_le_mul_of_nonneg_right mult xp.le
    exact_mod_cast (show (∑ p ∈ x.primesLE, ((F x p).card:ℝ)*(↑(M*x/p:ℕ)+1)) ≤ M*x by
      nlinarith only [h,h1,h2])
  obtain ⟨b,legal,covered⟩ := normalized_maximum x (M*x) (F x) room
  refine ⟨Erdos687.Y x-M*x,b,?_,legal,covered⟩
  have cost : (M:ℝ)*x ≤ ε*(Erdos687.Y x:ℝ) := by
    have h := (le_div_iff₀ xp).mp growth
    rw [div_mul_eq_mul_div,div_le_iff₀ eps] at h
    linarith
  have bound : Erdos687.Y x ≤ Erdos687.Y x-M*x+M*x := by omega
  have lifted : (Erdos687.Y x:ℝ) ≤ (↑(Erdos687.Y x-M*x):ℝ)+M*x := by exact_mod_cast bound
  linarith

end ListesDenses687
#print axioms ListesDenses687.normalized_maximum
#print axioms ListesDenses687.count_bound
#print axioms ListesDenses687.mass_le_neg_log
#print axioms ListesDenses687.near_maximum
