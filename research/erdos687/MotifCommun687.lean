import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace MotifCommun687
open Finset

theorem common_pattern {ι : Type*} [DecidableEq ι] (C : Finset ι) (F : ι → Finset ℕ)
    {L j t : ℕ} (fits : ∀ i ∈ C, F i ⊆ range L)
    (mass : C.card*j + L*(L.choose j*t) < ∑ i ∈ C, (F i).card) :
    ∃ D ∈ (range L).powersetCard j, t < (C.filter fun i => D ⊆ F i).card := by
  classical
  let G := C.filter fun i => j ≤ (F i).card
  have upper : (∑ i ∈ C, (F i).card) ≤ C.card*j + L*G.card := by
    calc
      _ ≤ ∑ i ∈ C, (j + if j ≤ (F i).card then L else 0) := by
        apply sum_le_sum
        intro i hi
        have bound := card_le_card (fits i hi)
        rw [card_range] at bound
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp [G,Nat.mul_comm]
  have many : L.choose j*t < G.card := by
    by_contra! h
    exact (not_lt_of_ge (upper.trans (Nat.add_le_add_left (Nat.mul_le_mul_left L h) _))) mass
  let pick (i : ι) := if h : j ≤ (F i).card then (exists_subset_card_eq h).choose else ∅
  have picked {i : ι} (hi : i ∈ G) : pick i ⊆ F i ∧ (pick i).card=j := by
    have good := (mem_filter.mp hi).2
    simpa only [pick,dif_pos good] using (exists_subset_card_eq good).choose_spec
  obtain ⟨D,hD,more⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := pick) (s := G) (t := (range L).powersetCard j)
    (fun i hi => mem_powersetCard.mpr ⟨(picked hi).1.trans (fits i (mem_filter.mp hi).1),(picked hi).2⟩)
    (by simpa using many)
  refine ⟨D,hD,more.trans_le (card_le_card ?_)⟩
  intro i hi
  obtain ⟨inside,eq⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp inside).1,eq ▸ (picked inside).1⟩

def cells (P : Finset ℕ) (H L : ℕ) : Finset (ℕ × ℕ) :=
  P.biUnion fun p => (range (H/p/L+1)).image fun b => (p,b)

def point (a : ℕ → ℕ) (L : ℕ) (w : ℕ × ℕ) (d : ℕ) : ℕ :=
  a w.1%w.1 + w.1*(w.2*L+d)

def owned_offsets (S : Finset ℕ) (a owner : ℕ → ℕ) (L : ℕ) (w : ℕ × ℕ) :=
  (range L).filter fun d => point a L w d ∈ S ∧ owner (point a L w d)=w.1

theorem cell_mass (S P : Finset ℕ) (a owner : ℕ → ℕ) {H L : ℕ} (hL : 0 < L)
    (inside : ∀ n ∈ S, n ≤ H)
    (owns : ∀ {n}, n ∈ S → owner n ∈ P ∧ n%(owner n)=a (owner n)%(owner n)) :
    S.card ≤ ∑ w ∈ cells P H L, (owned_offsets S a owner L w).card := by
  classical
  let key (n : ℕ) := (owner n,n/(owner n)/L)
  let F := owned_offsets S a owner L
  have maps (n : ℕ) (hn : n ∈ S) : key n ∈ cells P H L := by
    apply mem_biUnion.mpr
    refine ⟨owner n,(owns hn).1,mem_image.mpr ⟨n/(owner n)/L,?_,rfl⟩⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (inside n hn))))
  have restore (w : ℕ × ℕ) {n : ℕ} (hn : n ∈ S) (hk : key n=w) :
      point a L w ((n/w.1)%L)=n := by
    subst w
    dsimp only [key,point]
    rw [show n/(owner n)/L*L+(n/(owner n))%L=n/(owner n) by
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div],← (owns hn).2,Nat.mod_add_div]
  have fiber (w : ℕ × ℕ) : (S.filter fun n => key n=w).card ≤ (F w).card := by
    apply card_le_card_of_injOn fun n => (n/w.1)%L
    · intro n hn
      obtain ⟨ns,k⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),?_⟩
      rw [restore w ns k]
      exact ⟨ns,congrArg Prod.fst k⟩
    · intro n hn m hm e
      obtain ⟨ns,k⟩ := mem_filter.mp hn
      obtain ⟨ms,l⟩ := mem_filter.mp hm
      exact (restore w ns k).symm.trans ((congrArg (point a L w) e).trans (restore w ms l))
  conv_lhs => rw [card_eq_sum_card_fiberwise maps]
  exact sum_le_sum fun w _ => fiber w

theorem cell_count (P : Finset ℕ) (H L : ℕ) :
    (cells P H L).card ≤ ∑ p ∈ P, (H/p/L+1) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p _
  exact card_image_le.trans (card_range _).le

/-- Each hit is assigned one owner. Copies in distinct occupied cells
are vertex-disjoint at positive moduli. -/
theorem cover_pattern (S P : Finset ℕ) (a : ℕ → ℕ) {H L j t : ℕ} (hL : 0 < L)
    (inside : ∀ n ∈ S, n ≤ H) (covers : ∀ n ∈ S, ∃ p ∈ P, n%p=a p%p)
    (mass : (∑ p ∈ P, (H/p/L+1))*j + L*(L.choose j*t) < S.card) :
    ∃ owner : ℕ → ℕ, (∀ n ∈ S, owner n ∈ P ∧ n%(owner n)=a (owner n)%(owner n)) ∧
    ∃ D ∈ (range L).powersetCard j, t < ((cells P H L).filter fun w =>
      ∀ d ∈ D, point a L w d ∈ S ∧ owner (point a L w d) = w.1).card := by
  classical
  let owner (n : ℕ) := if h : n ∈ S then (covers n h).choose else 0
  have owns {n : ℕ} (hn : n ∈ S) : owner n ∈ P ∧ n%(owner n)=a (owner n)%(owner n) := by
    simpa only [owner,dif_pos hn] using (covers n hn).choose_spec
  have total := cell_mass S P a owner hL inside (fun hn => owns hn)
  obtain ⟨D,hD,repeated⟩ := common_pattern (cells P H L) (owned_offsets S a owner L) (j := j) (t := t)
    (fun w _ => filter_subset _ _) ((Nat.add_le_add_right (Nat.mul_le_mul_right j (cell_count P H L)) _).trans_lt
      (mass.trans_le total))
  refine ⟨owner,fun n hn => owns hn,D,hD,repeated.trans_le (card_le_card ?_)⟩
  intro w hw
  obtain ⟨wc,sub⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨wc,fun d hd => (mem_filter.mp (sub hd)).2⟩

end MotifCommun687
#print axioms MotifCommun687.common_pattern
#print axioms MotifCommun687.cell_mass
#print axioms MotifCommun687.cover_pattern
