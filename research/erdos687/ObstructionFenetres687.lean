import TestMultiperiodique687

namespace ObstructionFenetres687
open Finset FibreBlocExacte687 TestMultiperiodique687

private theorem same_steps {a b p : ℤ} (h : a ≡ b [ZMOD p]) (K W m : ℕ) :
    steps K W ((m:ℤ)*a) p = steps K W ((m:ℤ)*b) p := by
  ext s
  simp only [steps,mem_filter,and_congr_right_iff]
  intro _
  have eqn := (((h.mul_left (m:ℤ)).mul_right s.1).add_right s.2)
  rw [← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
  exact ⟨fun e => eqn.symm.trans e,fun e => eqn.trans e⟩

private theorem total {p : ℕ} [Fact p.Prime] (K W m A X : ℕ) (kp : K≤p) (wp : 0<W)
    (unit : (m : ZMod p)≠0) :
    (∑ i ∈ range X, (steps K W ((m:ℤ)*((A+i:ℕ):ℤ)) p).card) ≤
      ((X-1)/p+1)*((K-1)*(2*W-1)) := by
  classical
  let g (i : ℕ) : ZMod p := (A+i:ℕ)
  let cost (h : ZMod p) := (steps K W ((m:ℤ)*h.val) p).card
  have val (i : ℕ) : (g i).val = (A+i)%p := ZMod.val_natCast p (A+i)
  have eqn (i : ℕ) : steps K W ((m:ℤ)*((A+i:ℕ):ℤ)) p =
      steps K W ((m:ℤ)*(g i).val) p := by
    apply same_steps
    rw [val]
    simp only [Int.ModEq,Int.natCast_mod,Int.emod_emod]
  have cap (h : ZMod p) : ((range X).filter fun i => g i=h).card ≤ (X-1)/p+1 := by
    apply le_trans (card_le_card ?_) (repeats (p := p) (X := X) A h.val (Fact.out : p.Prime).pos)
    intro i hi
    obtain ⟨hx,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hx,(val i).symm.trans (congrArg ZMod.val e)⟩
  calc
    _ = ∑ i ∈ range X, cost (g i) := sum_congr rfl fun i _ => congrArg card (eqn i)
    _ = ∑ h : ZMod p, ∑ i ∈ range X, if g i=h then cost h else 0 := by
      rw [sum_comm]
      simp
    _ = ∑ h : ZMod p, ((range X).filter fun i => g i=h).card * cost h := by
      apply sum_congr rfl
      intro h _
      rw [← sum_filter]
      simp
    _ ≤ ∑ h : ZMod p, ((X-1)/p+1)*cost h := sum_le_sum fun h _ => Nat.mul_le_mul_right _ (cap h)
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (fun n => ((X-1)/p+1)*n) (cycle K W m kp wp unit)

/-- A single set of final prime residues must pass this joint test for
all sampled multipliers. The translate of the window may be different
at every multiplier, even if chosen after observing the survivor set. -/
theorem test (S : Set ℤ) (P : Finset ℕ) (K W m A X : ℕ) (origin : ℕ → ℤ)
    (wp : 0<W) (primes : ∀ p ∈ P, Nat.Prime p)
    (large : ∀ p ∈ P, K≤p ∧ W≤p) (unit : ∀ p ∈ P, ¬p ∣ m)
    (covered : ∃ a : ℕ → ℤ, ∀ n ∈ S, ∃ p ∈ P, n ≡ a p [ZMOD (p:ℤ)]) :
    let box := Ico (0:ℤ) (K:ℤ) ×ˢ Ico (0:ℤ) (W:ℤ)
    let stock (i : ℕ) := Set.ncard {s ∈ (box : Set (ℤ × ℤ)) |
      origin i+(((m:ℤ)*((A+i:ℕ):ℤ))*s.1+s.2) ∈ S}
    (∑ i ∈ range X, (stock i-P.card)) ≤
      (K-1)*(2*W-1)*(∑ p ∈ P, ((X-1)/p+1)) := by
  classical
  obtain ⟨a,cover⟩ := covered
  let box := Ico (0:ℤ) (K:ℤ) ×ˢ Ico (0:ℤ) (W:ℤ)
  let M (i : ℕ) := (m:ℤ)*((A+i:ℕ):ℤ)
  let F (i : ℕ) := box.filter fun s => origin i+(M i*s.1+s.2) ∈ S
  have stock (i : ℕ) : Set.ncard {s ∈ (box : Set (ℤ × ℤ)) |
      origin i+(M i*s.1+s.2) ∈ S} = (F i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext s; simp [F]
  change (∑ i ∈ range X, (Set.ncard {s ∈ (box : Set (ℤ × ℤ)) |
    origin i+(M i*s.1+s.2) ∈ S}-P.card)) ≤ _
  simp_rw [stock]
  rw [mul_sum]
  apply aggregate P (range X) (fun i => (F i).card)
    (fun p i => (steps K W (M i) p).card)
  · intro i _
    let row (p : ℕ) := fiber K W (M i) p (a p-origin i)
    have sub : F i ⊆ P.biUnion row := by
      intro s hs
      obtain ⟨inside,surv⟩ := mem_filter.mp hs
      obtain ⟨p,hp,hit⟩ := cover _ surv
      apply mem_biUnion.mpr
      refine ⟨p,hp,mem_filter.mpr ⟨inside,?_⟩⟩
      simpa only [add_sub_cancel_left] using hit.sub_right (origin i)
    exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun p hp => by
      simpa only [Nat.add_comm] using upper (M := M i) (K := (K:ℤ))
        (show (W:ℤ) ≤ (p:ℤ) by exact_mod_cast (large p hp).2) (a p-origin i)))
  · intro p hp
    letI : Fact p.Prime := ⟨primes p hp⟩
    simpa only [Nat.mul_comm] using total (p := p) K W m A X (large p hp).1 wp
      (fun e => unit p hp ((ZMod.natCast_eq_zero_iff _ _).mp e))

end ObstructionFenetres687
#print axioms ObstructionFenetres687.test
