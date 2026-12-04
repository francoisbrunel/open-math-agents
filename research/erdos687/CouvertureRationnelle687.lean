import InverseNatif687
import TestsProteges687

namespace CouvertureRationnelle687
open Finset Distribution687

/-- A displacement surviving the prescribed middle either is smooth
or has a single large prime and a bounded complementary factor. -/
theorem layers {t w u : ℕ} (ht : 0<t) (short : t<u*u)
    (middle : ∀ p, p.Prime → p∣t → w<p → u<p) :
    (∀ p, p.Prime → p∣t → p≤w) ∨
    ∃ m q : ℕ, t = m * q ∧ q.Prime ∧ u < q ∧ 0 < m ∧ m < u ∧
      ∀ p, p.Prime → p∣m → p≤w := by
  by_cases smooth : ∀ p, p.Prime → p∣t → p≤w
  · exact Or.inl smooth
  · push Not at smooth
    obtain ⟨q,pr,dv,big⟩ := smooth
    have above := middle q pr dv big
    obtain ⟨m,eqn⟩ := dv
    have mp : 0 < m := by by_contra! zero; simp [eqn,show m=0 by omega] at ht
    have small : m < u := by
      by_contra! large
      have h := Nat.mul_le_mul above.le large
      omega
    refine Or.inr ⟨m,q,eqn.trans (Nat.mul_comm ..),pr,above,mp,small,?_⟩
    intro p prime divides
    by_contra! bad
    have limit := Nat.le_of_dvd mp divides
    exact (middle p prime (divides.trans (eqn ▸ dvd_mul_left m q)) bad).not_ge
      (limit.trans small.le)

/-- Preserve all prescribed middle residues in a completion. The
integer budget is the exact first moment over the free prefix. -/
theorem complete (S P M Q : Finset ℕ) (mid : ℕ → ℕ) (dis : Disjoint P Q)
    (free : Disjoint (P∪Q) M) (pos : ∀ p∈P, 0<p)
    (budget : (S.filter (fun n => ∀ p∈M, n%p≠mid p%p)).card *
      (∏ p∈P,(p-1)) ≤ Q.card * ∏ p∈P,p) :
    ∃ a : ℕ → ℕ, (∀ p∈M, a p=mid p) ∧
      (∀ n∈S, ∃ p∈(P∪Q)∪M, n%p=a p%p) := by
  classical
  let T := S.filter (fun n => ∀ p∈M,n%p≠mid p%p)
  have poss : (choices P ∅).Nonempty := by
    exact ⟨fun p => ⟨0,pos p p.property⟩,by simp [choices,allowed]⟩
  have singleton (n : ℕ) : (∏ p∈P,(allowed (insert n ∅) p).card)=∏ p∈P,(p-1) := by
    apply prod_congr rfl
    intro p hp
    simp [allowed_card _ (pos p hp)]
  have none : (∏ p∈P,(allowed ∅ p).card)=∏ p∈P,p := by simp [allowed]
  have paid : ∑ n∈T, ∏ p∈P,(allowed (insert n ∅) p).card ≤ Q.card*∏ p∈P,(allowed ∅ p).card := by
    rw [sum_congr rfl (fun n _ => singleton n),none]
    simpa [T] using budget
  obtain ⟨rows,hit,_⟩ := TestsProteges687.cover P Q ∅ T Q.card dis poss paid
    (fun _ _ => by simp [ReparationProtegee687.allowed]) (fun _ _ => ⟨0,by simp⟩)
  refine ⟨fun p => if p∈M then mid p else rows p,fun p hp => by simp [hp],?_⟩
  intro n hn
  by_cases covered : ∃ p∈M,n%p=mid p%p
  · obtain ⟨p,hp,e⟩ := covered
    exact ⟨p,mem_union_right _ hp,by simpa [hp] using e⟩
  · push Not at covered
    obtain ⟨p,hp,e⟩ := hit n (mem_filter.mpr ⟨hn,covered⟩)
    have out : p∉M := fun hm => Finset.disjoint_left.mp free hp hm
    exact ⟨p,mem_union_left _ hp,by simpa [out] using e⟩

theorem catalogue {x H : ℕ} (P M Q : Finset ℕ) (mid : ℕ → ℕ)
    (inc : (P∪Q)∪M ⊆ x.primesLE) (dis : Disjoint P Q) (free : Disjoint (P∪Q) M)
    (budget : ((Icc 1 H).filter (fun n => ∀ p∈M,n%p≠mid p%p)).card *
      (∏ p∈P,(p-1)) ≤ Q.card * ∏ p∈P,p) : H≤Erdos687.Y x := by
  obtain ⟨a,_,h⟩ := complete (Icc 1 H) P M Q mid dis free
    (fun p hp => (Nat.mem_primesLE.mp (inc (mem_union_left _ (mem_union_left _ hp)))).2.pos) budget
  apply Transfert687.le_Y_of_covered
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨p,hp,eqn⟩ := h n hn
  obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (inc hp)
  exact ⟨p,le,prime,eqn⟩

end CouvertureRationnelle687
#print axioms CouvertureRationnelle687.layers
#print axioms CouvertureRationnelle687.complete
#print axioms CouvertureRationnelle687.catalogue
