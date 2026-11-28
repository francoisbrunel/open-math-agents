import StockPremierPuissance687
import CapacitePuissance687
import LignesPuissances687

namespace PerturbationPuissance687
open Filter Finset Transfert687

private theorem residual {z x H : ℕ} (a : ℕ → ℕ) :
    ((survivors z H a).card:ℝ) ≤ ((survivors x H a).card:ℝ) +
      ∑ p ∈ x.primesLE \ z.primesLE, (charge (survivors z H a) a p:ℝ) := by
  classical
  let S := survivors z H a
  let F (p : ℕ) := S.filter fun n => n%p=a p%p
  have sub : S ⊆ survivors x H a ∪ (x.primesLE \ z.primesLE).biUnion F := by
    intro n hn
    by_cases h : n ∈ survivors x H a
    · exact mem_union_left _ h
    obtain ⟨fits,avoid⟩ := mem_filter.mp hn
    have ex : ¬∀ p ∈ x.primesLE, n%p ≠ a p%p := fun t => h (mem_filter.mpr ⟨fits,t⟩)
    push Not at ex
    obtain ⟨p,hp,hit⟩ := ex
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun e => avoid p e hit⟩,
      mem_filter.mpr ⟨hn,hit⟩⟩)
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  change (S.card:ℝ) ≤ _ + ∑ p ∈ x.primesLE \ z.primesLE, ((F p).card:ℝ)
  exact_mod_cast bound

def changed (z : ℕ) (a : ℕ → ℕ) := z.primesLE.filter fun p => a p%p ≠ 0

private theorem early_loss {z : ℕ} (hz : 1024 ≤ z) (a : ℕ → ℕ) :
    (((z^2).primesLE \ z.primesLE).card:ℝ) ≤ ((survivors z (z^2) a).card:ℝ) +
      (68*(z:ℝ)^2/Real.log z)*∑ p ∈ changed z a, (1:ℝ)/p := by
  classical
  let Q := (z^2).primesLE \ z.primesLE
  let Z := survivors z (z^2) fun _ => 0
  let F (p : ℕ) := Z.filter fun n => n%p=a p%p
  have sub : Q ⊆ survivors z (z^2) a ∪ (changed z a).biUnion F := by
    intro q hq
    obtain ⟨upper,out⟩ := mem_sdiff.mp hq
    obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp upper
    have fits : q ∈ Icc 1 (z^2) := mem_Icc.mpr ⟨pr.pos,cap⟩
    have clean {p : ℕ} (hp : p ∈ z.primesLE) : q%p ≠ 0 := by
      intro bad
      rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero bad) with e | rfl
      · exact (Nat.mem_primesLE.mp hp).2.ne_one e
      · exact out hp
    have qz : q ∈ Z := mem_filter.mpr ⟨fits,fun p hp => by simpa using clean hp⟩
    by_cases h : q ∈ survivors z (z^2) a
    · exact mem_union_left _ h
    have ex : ¬∀ p ∈ z.primesLE, q%p ≠ a p%p := fun t => h (mem_filter.mpr ⟨fits,t⟩)
    push Not at ex
    obtain ⟨p,hp,hit⟩ := ex
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,fun e => clean hp (hit.trans e)⟩,
      mem_filter.mpr ⟨qz,hit⟩⟩)
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  calc
    _ ≤ ((survivors z (z^2) a).card:ℝ) + ∑ p ∈ changed z a, ((F p).card:ℝ) := by exact_mod_cast count
    _ ≤ _ := by
      rw [mul_sum]
      refine add_le_add le_rfl ?_
      apply sum_le_sum
      intro p hp
      obtain ⟨small,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      simpa [F,Z,div_eq_mul_inv] using LignesPuissances687.prime_power (j := 1) hz pr
        (by simpa using small) (fun _ => 0) (a p)

theorem loss : ∀ᶠ k : ℕ in atTop, ∀ a : ℕ → ℕ,
    (1/1000:ℝ)*(k:ℝ)^20/Real.log k < ((survivors (k^12) (k^20) a).card:ℝ) +
      (68*(k:ℝ)^20/(10*Real.log k))*∑ p ∈ changed (k^10) a, (1:ℝ)/p := by
  filter_upwards [StockPremierPuissance687.stock,CapacitePuissance687.charge_bound,
    eventually_ge_atTop (1024:ℕ)] with k stock budget hk
  intro a
  have hz : 1024 ≤ k^10 := hk.trans (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 10)))
  have early := early_loss hz a
  rw [← pow_mul] at early
  norm_num only [Nat.reduceMul,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,← pow_mul] at early
  have late := residual (z := k^10) (x := k^12) (H := k^20) a
  have cap := budget a
  rw [mul_div_assoc] at stock cap ⊢
  linarith only [stock,early,late,cap]

end PerturbationPuissance687
#print axioms PerturbationPuissance687.loss
