import PaquetsFinaux687

namespace EchangesMaximaux687
open Finset Extension687

noncomputable def exposed (x : ℕ) (a : ℕ → ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Icc 1 (Erdos687.Y x + 1)).filter fun n =>
    ∀ p ∈ x.primesLE \ Q, n % p ≠ a p % p

/-- Even when every released prime may choose a new class, some exposed
point of the extended interval must escape. -/
theorem no_completion (x : ℕ) (a : ℕ → ℕ) {Q : Finset ℕ}
    (allowed : Q ⊆ x.primesLE) : ¬ Completes (exposed x a Q) Q := by
  classical
  rintro ⟨b, hb⟩
  have cover : Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
    refine ⟨fun p => if p ∈ Q then b p else a p, ?_⟩
    intro n hn
    by_cases h : ∀ p ∈ x.primesLE \ Q, n % p ≠ a p % p
    · obtain ⟨p,hp,hit⟩ := hb n (mem_filter.mpr ⟨hn,h⟩)
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (allowed hp)
      exact ⟨p,le,pr,by simpa [hp,Nat.ModEq] using hit⟩
    · push Not at h
      obtain ⟨p,hp,hit⟩ := h
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hin
      exact ⟨p,le,pr,by simpa [hout,Nat.ModEq] using hit⟩
  have := Transfert687.le_Y_of_covered cover
  omega

/-- The union of any proposed replacement classes (allowing overlaps and
packets of unequal sizes) leaves strictly more holes than spare primes. -/
theorem residual_deficit {x : ℕ} (a b : ℕ → ℕ) {Q R : Finset ℕ}
    (allowed : Q ⊆ x.primesLE) (used : R ⊆ Q) :
    (Q \ R).card < ((exposed x a Q).filter fun n =>
      ∀ p ∈ R, n % p ≠ b p % p).card := by
  classical
  by_contra! budget
  obtain ⟨c,hc⟩ := completes_of_card budget
  apply no_completion x a allowed
  refine ⟨fun p => if p ∈ R then b p else c p, ?_⟩
  intro n hn
  by_cases h : ∀ p ∈ R, n % p ≠ b p % p
  · obtain ⟨p,hp,hit⟩ := hc n (mem_filter.mpr ⟨hn,h⟩)
    obtain ⟨hq,hr⟩ := mem_sdiff.mp hp
    exact ⟨p,hq,by simpa [hr] using hit⟩
  · push Not at h
    obtain ⟨p,hp,hit⟩ := h
    exact ⟨p,used hp,by simpa [hp] using hit⟩

def owners (x : ℕ) (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  x.primesLE.filter fun p => n % p = a p % p

noncomputable def shared (x : ℕ) (a : ℕ → ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Icc 1 (Erdos687.Y x)).filter fun n =>
    owners x a n ⊆ Q ∧ 2 ≤ (owners x a n).card

/-- Each disjoint pair saves a prime, so at a maximum every saving
must be paid for by a different shared interior point. -/
theorem pairs_force_shared {x : ℕ} (a u b : ℕ → ℕ) {Q R : Finset ℕ}
    (cover : ∀ n ∈ Icc 1 (Erdos687.Y x), (owners x a n).Nonempty)
    (allowed : Q ⊆ x.primesLE) (used : R ⊆ Q)
    (privatePoints : ∀ n ∈ Icc 1 (Erdos687.Y x), ∀ p ∈ Q,
      owners x a n = {p} → n = u p)
    (G : ℕ → Finset ℕ) (inside : ∀ p ∈ R, G p ⊆ exposed x a Q)
    (size : ∀ p ∈ R, (G p).card = 2)
    (separate : (↑R : Set ℕ).PairwiseDisjoint G)
    (residue : ∀ p ∈ R, ∀ n ∈ G p, n % p = b p % p) :
    R.card ≤ (shared x a Q).card := by
  classical
  have sub : exposed x a Q ⊆ insert (Erdos687.Y x + 1) (Q.image u ∪ shared x a Q) := by
    intro n hn
    obtain ⟨hi,avoid⟩ := mem_filter.mp hn
    by_cases last : n = Erdos687.Y x + 1
    · exact mem_insert.mpr (Or.inl last)
    have hi' : n ∈ Icc 1 (Erdos687.Y x) := by
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨lo,by omega⟩
    have allQ : owners x a n ⊆ Q := by
      intro p hp
      obtain ⟨inP,hit⟩ := mem_filter.mp hp
      by_contra outside
      exact avoid p (mem_sdiff.mpr ⟨inP,outside⟩) hit
    apply mem_insert_of_mem
    apply mem_union.mpr
    by_cases many : 2 ≤ (owners x a n).card
    · exact Or.inr (mem_filter.mpr ⟨hi',allQ,many⟩)
    · have pos := card_pos.mpr (cover n hi')
      obtain ⟨p,eq⟩ := card_eq_one.mp (show (owners x a n).card = 1 by omega)
      have hp := allQ (show p ∈ owners x a n by simp [eq])
      exact Or.inl (mem_image.mpr ⟨p,hp,(privatePoints n hi' p hp eq).symm⟩)
  have hc := card_le_card sub
  have hi := card_insert_le (Erdos687.Y x + 1) (Q.image u ∪ shared x a Q)
  have hu := card_union_le (Q.image u) (shared x a Q)
  have hm : (Q.image u).card ≤ Q.card := card_image_le
  by_contra! bad
  apply no_completion x a allowed
  apply PaquetsFinaux687.completes_of_packets used G b inside size separate residue
  omega

/-- A collision in one alternative class has a shared witness whose
entire set of owners lies among the released primes. -/
theorem collision_witness {x p n m : ℕ} (a u : ℕ → ℕ) {Q : Finset ℕ}
    (cover : ∀ k ∈ Icc 1 (Erdos687.Y x), (owners x a k).Nonempty)
    (allowed : Q ⊆ x.primesLE) (hp : p ∈ Q)
    (privatePoints : ∀ k ∈ Icc 1 (Erdos687.Y x), ∀ q ∈ Q,
      owners x a k = {q} → k = u q)
    (hn : n ∈ exposed x a Q) (hm : m ∈ exposed x a Q)
    (diff : n ≠ m) (hit : m % p = n % p) : (shared x a Q).Nonempty := by
  have h := pairs_force_shared a u (fun _ => n) cover allowed
    (show ({p} : Finset ℕ) ⊆ Q by simpa using hp) privatePoints (fun _ => {n,m})
    (by intro _ _ k hk; simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption) (by simp [diff])
    (by simp [Set.PairwiseDisjoint,Set.Pairwise])
    (by simpa using hit)
  exact card_pos.mp (by simpa using h)

end EchangesMaximaux687
#print axioms EchangesMaximaux687.no_completion
#print axioms EchangesMaximaux687.residual_deficit
#print axioms EchangesMaximaux687.pairs_force_shared
#print axioms EchangesMaximaux687.collision_witness
