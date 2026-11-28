import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! With two endpoint residues, a prime and its complementary almost
prime cannot both be covered if their union has only one small divisor. -/
namespace RefletsChen687

def misses (x n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ p ≤ x, p.Prime → ¬ n ≡ a p [MOD p]

theorem reflected {x ell m : ℕ} (a : ℕ → ℕ) (prime : ell.Prime) (large : x < ell)
    (unique : ∀ p ≤ x, p.Prime → p ∣ m → ∀ q ≤ x, q.Prime → q ∣ m → p=q)
    (ends : ∀ p ≤ x, p.Prime → (a p ≡ 0 [MOD p]) ∨ (a p ≡ ell+m [MOD p])) :
    misses x ell a ∨ misses x m a := by
  have avoid (p : ℕ) (hx : p ≤ x) (hp : p.Prime) (dv : p ∣ ell) : False := by
    rcases (Nat.dvd_prime prime).mp dv with h | h
    · exact hp.ne_one h
    · omega
  unfold misses
  by_contra! fail
  obtain ⟨⟨p,hpx,hp,hitp⟩,⟨q,hqx,hq,hitq⟩⟩ := fail
  have pd : p ∣ m := by
    rcases ends p hpx hp with left | right
    · exact (avoid p hpx hp (Nat.modEq_zero_iff_dvd.mp (hitp.trans left))).elim
    · simpa using (Nat.modEq_iff_dvd' (by omega : ell ≤ ell+m)).mp (hitp.trans right)
  have qd : q ∣ m := by
    rcases ends q hqx hq with left | right
    · exact Nat.modEq_zero_iff_dvd.mp (hitq.trans left)
    · have dv : q ∣ ell := by
        simpa using (Nat.modEq_iff_dvd' (by omega : m ≤ ell+m)).mp (hitq.trans right)
      exact (avoid q hqx hq dv).elim
  obtain rfl := unique p hpx hp pd q hqx hq qd
  exact avoid p hpx hp (Nat.modEq_zero_iff_dvd.mp
    ((hitp.trans hitq.symm).trans (Nat.modEq_zero_iff_dvd.mpr pd)))

theorem semiprime {x ell u v : ℕ} (a : ℕ → ℕ) (prime : ell.Prime) (large : x < ell)
    (up : u.Prime) (vp : v.Prime) (vlarge : x < v)
    (ends : ∀ p ≤ x, p.Prime → (a p ≡ 0 [MOD p]) ∨ (a p ≡ ell+u*v [MOD p])) :
    misses x ell a ∨ misses x (u*v) a := by
  apply reflected a prime large _ ends
  have same (p : ℕ) (px : p ≤ x) (pp : p.Prime) (pd : p ∣ u*v) : p=u := by
    rcases pp.dvd_mul.mp pd with h | h
    · exact ((Nat.dvd_prime up).mp h).resolve_left pp.ne_one
    · rcases (Nat.dvd_prime vp).mp h with h | h
      · exact (pp.ne_one h).elim
      · omega
  intro p px pp pd q qx qp qd
  exact (same p px pp pd).trans (same q qx qp qd).symm

theorem asymmetric_powers {x ell r q u v : ℕ} (a : ℕ → ℕ) (prime : ell.Prime) (large : x < ell)
    (form : r=1 ∨ r.Prime) (qp : q.Prime) (imbalance : r^u ≤ q^v)
    (length : x^(v+u) < (r*q)^u)
    (ends : ∀ p ≤ x, p.Prime → (a p ≡ 0 [MOD p]) ∨ (a p ≡ ell+r*q [MOD p])) :
    misses x ell a ∨ misses x (r*q) a := by
  have qlarge : x < q := by
    by_contra! h
    have lim : (r*q)^u ≤ q^(v+u) := by
      rw [mul_pow,pow_add]
      exact Nat.mul_le_mul_right _ imbalance
    exact (Nat.not_lt_of_ge (lim.trans (Nat.pow_le_pow_left h (v+u)))) length
  rcases form with h | hp
  · subst r
    simp only [one_mul] at ends ⊢
    apply reflected a prime large _ ends
    intro p px pp pd
    rcases (Nat.dvd_prime qp).mp pd with bad | same
    · exact (pp.ne_one bad).elim
    · omega
  · exact semiprime a prime large hp qp qlarge ends

theorem asymmetric {x ell r q : ℕ} (a : ℕ → ℕ) (prime : ell.Prime) (large : x < ell)
    (form : r=1 ∨ r.Prime) (qp : q.Prime) (imbalance : r^10 ≤ q^9)
    (length : x^19 < (r*q)^10)
    (ends : ∀ p ≤ x, p.Prime → (a p ≡ 0 [MOD p]) ∨ (a p ≡ ell+r*q [MOD p])) :
    misses x ell a ∨ misses x (r*q) a :=
  asymmetric_powers a prime large form qp imbalance length ends

theorem count {N : ℕ} (witnesses survivors : Finset ℕ)
    (inside : ∀ p ∈ witnesses, p ≤ N)
    (mirror : ∀ p ∈ witnesses, p ∈ survivors ∨ N-p ∈ survivors) :
    witnesses.card ≤ 2*survivors.card := by
  let reflectedSet := survivors.image (fun n => N-n)
  have sub : witnesses ⊆ survivors ∪ reflectedSet := by
    intro p hp
    rcases mirror p hp with here | there
    · exact Finset.mem_union_left _ here
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨N-p,there,Nat.sub_sub_self (inside p hp)⟩
  have one := Finset.card_le_card sub
  have two := Finset.card_union_le survivors reflectedSet
  have three : reflectedSet.card ≤ survivors.card := Finset.card_image_le
  omega

open Classical in
/-- The public Li–Liu distinct-prime count can be used directly. The two
endpoint intervals are paid explicitly, even when their lengths overlap. -/
theorem finite_transfer_powers {N x y u v : ℕ} (a : ℕ → ℕ) (witnesses : Finset ℕ)
    (positive : 0 < u) (balance : x^(v+u) ≤ y^u)
    (rep : ∀ p ∈ witnesses, p.Prime ∧ ∃ r q : ℕ, (r=1 ∨ r.Prime) ∧
      q.Prime ∧ N=p+r*q ∧ r^u ≤ q^v)
    (ends : ∀ s ≤ x, s.Prime → (a s ≡ 0 [MOD s]) ∨ (a s ≡ N [MOD s])) :
    let survivors := (Finset.Ioo 0 N).filter (fun n => misses x n a)
    witnesses.card ≤ x+1 + (y+1) + 2*survivors.card := by
  classical
  let survivors := (Finset.Ioo 0 N).filter (fun n => misses x n a)
  let good := witnesses.filter (fun p => x < p ∧ y < N-p)
  have inside (p : ℕ) (hp : p ∈ witnesses) : p ≤ N := by
    obtain ⟨_,r,q,_,_,h,_⟩ := rep p hp
    omega
  have witness (p : ℕ) (hp : p ∈ good) : p ∈ survivors ∨ N-p ∈ survivors := by
    obtain ⟨inW,px,py⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,r,q,hr,hq,hn,hw⟩ := rep p inW
    have hand : N-p = r*q := by omega
    rw [hand] at py ⊢
    have sz : x^(v+u) < (r*q)^u := balance.trans_lt (Nat.pow_lt_pow_left py (by omega))
    have edge : ∀ s ≤ x, s.Prime → (a s ≡ 0 [MOD s]) ∨ (a s ≡ p+r*q [MOD s]) := by
      simpa only [← hn] using ends
    rcases asymmetric_powers a pp px hr hq hw sz edge with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨pp.pos,by omega⟩,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by have := pp.pos; omega⟩,h⟩)
  have cg := count good survivors (fun p hp => inside p (Finset.mem_filter.mp hp).1) witness
  let right := (Finset.range (y+1)).image (fun j => N-j)
  have cover : witnesses ⊆ (Finset.range (x+1) ∪ right) ∪ good := by
    intro p hp
    by_cases small : p ≤ x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    by_cases short : N-p ≤ y
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨N-p,Finset.mem_range.mpr (by omega),Nat.sub_sub_self (inside p hp)⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by omega,by omega⟩)
  have cr : right.card ≤ y+1 :=
    (Finset.card_image_le).trans (by rw [Finset.card_range])
  have cb := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have cl := Finset.card_union_le (Finset.range (x+1)) right
  rw [Finset.card_range] at cl
  change witnesses.card ≤ x+1+(y+1)+2*survivors.card
  omega

open Classical in
theorem finite_transfer {N x y : ℕ} (a : ℕ → ℕ) (witnesses : Finset ℕ)
    (balance : x^19 ≤ y^10)
    (rep : ∀ p ∈ witnesses, p.Prime ∧ ∃ r q : ℕ, (r=1 ∨ r.Prime) ∧
      q.Prime ∧ N=p+r*q ∧ r^10 ≤ q^9)
    (ends : ∀ s ≤ x, s.Prime → (a s ≡ 0 [MOD s]) ∨ (a s ≡ N [MOD s])) :
    let survivors := (Finset.Ioo 0 N).filter (fun n => misses x n a)
    witnesses.card ≤ x+1 + (y+1) + 2*survivors.card :=
  finite_transfer_powers (u:=10) (v:=9) a witnesses (by decide) balance rep ends

/-- Deleting witnesses touched by an exceptional row costs at most
the sum of the losses on the individual rows, with no disjointness required. -/
theorem count_with_changes {N : ℕ} (witnesses survivors rows : Finset ℕ)
    (lost : ℕ → Finset ℕ) (inside : ∀ p ∈ witnesses, p ≤ N)
    (mirror : ∀ p ∈ witnesses, (∀ s ∈ rows, p ∉ lost s) →
      p ∈ survivors ∨ N-p ∈ survivors) :
    witnesses.card ≤ 2*survivors.card + ∑ s ∈ rows, (lost s).card := by
  classical
  let bad := rows.biUnion lost
  let good := witnesses \ bad
  have pass : good.card ≤ 2*survivors.card := by
    apply count good survivors
    · exact fun p hp => inside p (Finset.mem_sdiff.mp hp).1
    · intro p hp
      obtain ⟨hw,hb⟩ := Finset.mem_sdiff.mp hp
      exact mirror p hw (fun s hs h => hb (Finset.mem_biUnion.mpr ⟨s,hs,h⟩))
  have cover : witnesses ⊆ good ∪ bad := by
    intro p hp
    by_cases hb : p ∈ bad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,hb⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add pass (Finset.card_biUnion_le)))

end RefletsChen687
#print axioms RefletsChen687.reflected
#print axioms RefletsChen687.semiprime
#print axioms RefletsChen687.asymmetric
#print axioms RefletsChen687.count
#print axioms RefletsChen687.finite_transfer
#print axioms RefletsChen687.count_with_changes
#print axioms RefletsChen687.finite_transfer_powers
