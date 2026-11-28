import EcartCommun687

namespace DoublementCube687
open Finset MotifCommun687 EcartCommun687

def copy (u p : ℕ) (D : Finset ℕ) := D.image fun d => u+p*d

def extend (D : Finset ℕ) (d : ℕ) := D ∪ D.image (· + d)

theorem double_copy (u p d : ℕ) (D : Finset ℕ) :
    copy u p (extend D d) = copy u p D ∪ copy (u+p*d) p D := by
  simp only [copy,extend,image_union,image_image,Function.comp_def]
  congr 1
  apply image_congr
  intro x _
  ring

theorem double_card {u p d : ℕ} {D : Finset ℕ}
    (sep : Disjoint (copy u p D) (copy (u+p*d) p D)) :
    (extend D d).card=2*D.card := by
  have separate : Disjoint D (D.image (·+d)) := by
    apply disjoint_left.mpr
    intro x hx other
    obtain ⟨y,hy,rfl⟩ := mem_image.mp other
    apply disjoint_left.mp sep (mem_image_of_mem (fun z => u+p*z) hx)
    exact mem_image.mpr ⟨y,hy,by ring⟩
  rw [extend,card_union_of_disjoint separate,card_image_of_injective]
  · omega
  · exact fun _ _ eq => Nat.add_right_cancel eq

theorem anchor_pairs (S P : Finset ℕ) (a owner : ℕ → ℕ) {H L t : ℕ} (hL : 0 < L)
    (pos : ∀ p ∈ P, 0 < p) (inside : ∀ n ∈ S, n ≤ H)
    (owns : ∀ {n}, n ∈ S → owner n ∈ P ∧ n%(owner n)=a (owner n)%(owner n))
    (mass : (∑ p ∈ P, (H/p/L+1))+L*t < S.card) :
    ∃ d ∈ range L, d ≠ 0 ∧ ∃ A ⊆ S, t < A.card ∧
      (∀ n ∈ A, n+owner n*d ∈ S ∧ owner (n+owner n*d)=owner n) ∧
      Disjoint A (A.image fun n => n+owner n*d) ∧ Set.InjOn (fun n => n+owner n*d) A := by
  classical
  obtain ⟨d,hd,dp,rep⟩ := owned_pairs S P a owner hL inside owns mass
  let F := owned_offsets S a owner L
  let G := (cells P H L).filter fun w => d ∈ deltas (F w) L
  let U (w : ℕ × ℕ) := point a L w (first (F w))
  let V (w : ℕ × ℕ) := point a L w (first (F w)+d)
  let key (n : ℕ) := (owner n,n/(owner n)/L)
  have decode (w : ℕ × ℕ) {e : ℕ} (he : e ∈ F w) :
      point a L w e ∈ S ∧ owner (point a L w e)=w.1 ∧ key (point a L w e)=w := by
    obtain ⟨er,ns,ow⟩ := mem_filter.mp he
    have hp : 0<w.1 := ow ▸ pos _ (owns ns).1
    refine ⟨ns,ow,?_⟩
    dsimp only [key]
    rw [ow]
    refine Prod.ext ?_ ?_
    · rfl
    change ((a w.1%w.1 + w.1*(w.2*L+e))/w.1)/L = w.2
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),Nat.zero_add,
      show w.2*L+e=e+L*w.2 by ring,Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt (mem_range.mp er),Nat.zero_add]
  have left (w) (hw : w ∈ G) := decode w (mem_filter.mp (mem_filter.mp hw).2).2.2.1
  have right (w) (hw : w ∈ G) := decode w (mem_filter.mp (mem_filter.mp hw).2).2.2.2
  have shift (w) (hw : w ∈ G) : U w+owner (U w)*d=V w := by
    rw [(left w hw).2.1]
    dsimp [U,V,point]
    ring
  have ui : Set.InjOn U G := by
    intro w hw v hv eq
    exact (left w hw).2.2.symm.trans ((congrArg key eq).trans (left v hv).2.2)
  refine ⟨d,hd,dp,G.image U,?_,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    exact (left w hw).1
  · rwa [card_image_of_injOn ui]
  · intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    rw [shift w hw]
    exact ⟨(right w hw).1,(right w hw).2.1.trans (left w hw).2.1.symm⟩
  · apply disjoint_left.mpr
    intro n hn hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨m,hm,eq⟩ := mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    rw [shift v hv] at eq
    have vw := (right v hv).2.2.symm.trans ((congrArg key eq).trans (left w hw).2.2)
    subst v
    have hp := pos _ (owns (left w hw).1).1
    have hdpos := Nat.mul_pos hp (Nat.pos_of_ne_zero dp)
    have contradiction : U w+owner (U w)*d=U w+0 := (shift w hw).trans eq
    exact (Nat.ne_of_gt hdpos) (Nat.add_left_cancel contradiction)
  · intro n hn m hm eq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    change U w+owner (U w)*d=U v+owner (U v)*d at eq
    rw [shift w hw,shift v hv] at eq
    exact congrArg U ((right w hw).2.2.symm.trans ((congrArg key eq).trans (right v hv).2.2))

end DoublementCube687
#print axioms DoublementCube687.double_copy
#print axioms DoublementCube687.double_card
#print axioms DoublementCube687.anchor_pairs
