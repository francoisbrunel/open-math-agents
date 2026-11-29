import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

namespace CoupureReparation687
open Finset

/-- Switch some rows of a one-hole starting assignment toward a full
target. J consists of rows already switched and K of rows still to
switch. F covers the sites common to the unchanged rows. -/
theorem bound (I F J K : Finset ℕ) (O R : ℕ → Finset ℕ) (u : ℕ)
    (initial : ∀ n ∈ I, n ≠ u → n ∉ F → (∃ p ∈ J, n ∈ O p) ∨ (∃ q ∈ K, n ∈ O q))
    (target : ∀ n ∈ I, n ∉ F → (∃ p ∈ J, n ∈ R p) ∨ (∃ q ∈ K, n ∈ R q))
    (first : ∃ p ∈ J, u ∈ R p) :
    let bad := I.filter fun n => n ∉ F ∧ (∀ p ∈ J, n ∉ R p) ∧ (∀ q ∈ K, n ∉ O q)
    bad.card ≤ ∑ pair ∈ J ×ˢ K, ((I ∩ O pair.1) ∩ R pair.2).card := by
  classical
  dsimp only
  apply le_trans (card_le_card (t := (J ×ˢ K).biUnion
    fun pair => (I ∩ O pair.1) ∩ R pair.2) ?_) card_biUnion_le
  intro n hn
  obtain ⟨within, notF, switched, remaining⟩ := mem_filter.mp hn
  obtain ⟨a, ha, hit⟩ := first
  have different : n ≠ u := fun eqn => switched a ha (eqn ▸ hit)
  obtain ⟨p, hp, old⟩ := (initial n within different notF).resolve_right
    (fun ⟨q, hq, oq⟩ => remaining q hq oq)
  obtain ⟨q, hq, new⟩ := (target n within notF).resolve_left
    (fun ⟨p, hp, rp⟩ => switched p hp rp)
  exact mem_biUnion.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩,
    mem_inter.mpr ⟨mem_inter.mpr ⟨within, old⟩, new⟩⟩

theorem sparse (I J K : Finset ℕ) (O R : ℕ → Finset ℕ)
    (linear : ∀ p ∈ J, ∀ q ∈ K, ((I ∩ O p) ∩ R q).card ≤ 1) :
    (∑ pair ∈ J ×ˢ K, ((I ∩ O pair.1) ∩ R pair.2).card) ≤ J.card * K.card := by
  calc
    _ ≤ ∑ _pair ∈ J ×ˢ K, 1 := sum_le_sum fun pair h => by
      obtain ⟨hp,hq⟩ := mem_product.mp h
      exact linear _ hp _ hq
    _ = _ := by simp

/-- Old and new prime rows of different moduli have capacity one
on any interval of length at most the product of their moduli. -/
theorem row_pair {p q L H a b : ℕ} (co : p.Coprime q) (short : H ≤ p*q) :
    ((Icc (L+1) (L+H)).filter fun n => n%p=a%p ∧ n%q=b%q).card ≤ 1 := by
  apply card_le_one.mpr
  intro n hn m hm
  obtain ⟨ni,np,nq⟩ := mem_filter.mp hn
  obtain ⟨mi,mp,mq⟩ := mem_filter.mp hm
  obtain ⟨nl,nh⟩ := mem_Icc.mp ni
  obtain ⟨ml,mh⟩ := mem_Icc.mp mi
  have same : Nat.ModEq (p*q) n m :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨np.trans mp.symm,nq.trans mq.symm⟩
  exact le_antisymm (same.le_of_lt_add (by omega)) (same.symm.le_of_lt_add (by omega))

end CoupureReparation687

#print axioms CoupureReparation687.bound
#print axioms CoupureReparation687.sparse
#print axioms CoupureReparation687.row_pair
