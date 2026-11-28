import CapacitePuissance687
import StockPremierPuissance687

namespace CentrePuissance687
open Finset Filter Transfert687
open scoped BigOperators

private theorem prime_witnesses {H x z b : ℕ} (hb : b ∈ Icc 1 (2*H+1))
    (a : ℕ → ℕ) (align : ∀ p ∈ z.primesLE, a p%p=b%p) :
    ∃ c : ℕ → ℕ, ((H.primesLE \ z.primesLE).card:ℝ) ≤
      ((survivors x (2*H+1) a).card:ℝ) +
        ∑ p ∈ x.primesLE \ z.primesLE, (charge (survivors z H c) c p:ℝ) := by
  classical
  let Q := H.primesLE \ z.primesLE
  let P := x.primesLE \ z.primesLE
  let f (q : ℕ) := if b ≤ H+1 then b+q else b-q
  obtain ⟨bl,bu⟩ := mem_Icc.mp hb
  have data {q : ℕ} (hq : q ∈ Q) : z < q ∧ q ≤ H ∧ q.Prime := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hq
    obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp hi
    exact ⟨lt_of_not_ge (fun h => ho (Nat.mem_primesLE.mpr ⟨h,pr⟩)),cap,pr⟩
  have fits (q : ℕ) (hq : q ∈ Q) : f q ∈ Icc 1 (2*H+1) := by
    have cap := (data hq).2.1
    apply mem_Icc.mpr
    dsimp [f]
    split <;> omega
  have hit (q : ℕ) (hq : q ∈ Q) (gone : f q ∉ survivors x (2*H+1) a) :
      ∃ p ∈ P, f q % p = a p % p := by
    obtain ⟨large,cap,prime⟩ := data hq
    have removed : ¬∀ p ∈ x.primesLE, f q%p ≠ a p%p :=
      fun h => gone (mem_filter.mpr ⟨fits q hq,h⟩)
    push_neg at removed
    obtain ⟨p,hp,ht⟩ := removed
    obtain ⟨px,pp⟩ := Nat.mem_primesLE.mp hp
    refine ⟨p,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨px,pp⟩,?_⟩,ht⟩
    intro early
    have eq : f q ≡ b [MOD p] := ht.trans (align p early)
    have div : p ∣ q := by
      by_cases h : b ≤ H+1
      · simpa [f,h] using eq.symm.dvd'
      · simpa [show b-f q=q by dsimp [f]; rw [if_neg h]; omega] using eq.dvd'
    rcases (Nat.dvd_prime prime).mp div with h | rfl
    · exact pp.ne_one h
    · exact (not_le_of_gt large) (Nat.mem_primesLE.mp early).1
  let seen (p : ℕ) := ∃ q ∈ Q, f q%p=a p%p
  let c (p : ℕ) := if p ≤ z then 0 else if h : seen p then h.choose else 0
  refine ⟨c,?_⟩
  let R (p : ℕ) := (survivors z H c).filter (fun n => n%p=c p%p)
  let untouched := Q.filter fun q => f q ∈ survivors x (2*H+1) a
  have lost : untouched.card ≤ (survivors x (2*H+1) a).card := by
    apply card_le_card_of_injOn f
    · exact fun q h => (mem_filter.mp h).2
    · intro q hq m hm eq
      have qcap := (data (mem_filter.mp hq).1).2.1
      have mcap := (data (mem_filter.mp hm).1).2.1
      dsimp [f] at eq
      split at eq <;> omega
  have subset : Q ⊆ untouched ∪ P.biUnion R := by
    intro q hq
    by_cases free : f q ∈ survivors x (2*H+1) a
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,free⟩)
    apply mem_union_right
    obtain ⟨large,cap,prime⟩ := data hq
    obtain ⟨p,hp,hqp⟩ := hit q hq free
    have pr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    have pl : ¬p ≤ z := fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    have hs : seen p := ⟨q,hq,hqp⟩
    have hr := hs.choose_spec
    have same : f q ≡ f hs.choose [MOD p] := hqp.trans hr.2.symm
    apply mem_biUnion.mpr
    refine ⟨p,hp,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.pos,cap⟩,?_⟩,?_⟩⟩
    · intro s hsm bad
      obtain ⟨sl,sp⟩ := Nat.mem_primesLE.mp hsm
      have div : s ∣ q := Nat.dvd_of_mod_eq_zero (by simpa [c,sl] using bad)
      rcases (Nat.dvd_prime prime).mp div with h | rfl
      · exact sp.ne_one h
      · omega
    · simp only [c,if_neg pl,dif_pos hs]
      by_cases h : b ≤ H+1
      · exact Nat.ModEq.add_left_cancel' b (by simpa [f,h] using same)
      · have rc := (data hr.1).2.1
        have complement (u : ℕ) (hu : u ≤ H) : f u+u=b := by
          simp only [f,if_neg h]
          exact Nat.sub_add_cancel (by omega)
        have sumEq := (complement q cap).trans (complement hs.choose rc).symm
        exact same.add_left_cancel (show f q+q ≡ f hs.choose+hs.choose [MOD p] by rw [sumEq])
  have total := (card_le_card subset).trans ((card_union_le _ _).trans
    (add_le_add lost (card_biUnion_le : (P.biUnion R).card ≤ ∑ p ∈ P, (R p).card)))
  change (Q.card:ℝ) ≤ ((survivors x (2*H+1) a).card:ℝ) + ∑ p ∈ P, ((R p).card:ℝ)
  exact_mod_cast total

theorem uncovered : ∀ᶠ k : ℕ in atTop, ∀ a : ℕ → ℕ, ∀ b ∈ Icc 1 (2*k^20+1),
    (∀ p ∈ (k^10).primesLE, a p%p=b%p) →
    (1/1000:ℝ)*(k:ℝ)^20/Real.log k < ((survivors (k^12) (2*k^20+1) a).card:ℝ) := by
  filter_upwards [CapacitePuissance687.charge_bound,StockPremierPuissance687.stock] with k budget stock
  intro a b hb align
  obtain ⟨c,h⟩ := prime_witnesses (x := k^12) hb a align
  have bound := budget c
  have gap := lt_of_lt_of_le stock h
  rw [mul_div_assoc] at gap bound ⊢
  linarith only [gap,bound]

end CentrePuissance687

#print axioms CentrePuissance687.uncovered
