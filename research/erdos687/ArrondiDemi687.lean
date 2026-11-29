import Mathlib.Tactic

namespace ArrondiDemi687
open Finset

def flip {ι : Type*} [DecidableEq ι] (p : ι) : Equiv.Perm (ι → Bool) where
  toFun a := Function.update a p (!a p)
  invFun a := Function.update a p (!a p)
  left_inv a := by funext q; by_cases h : q=p <;> simp [h,Function.update]
  right_inv a := by funext q; by_cases h : q=p <;> simp [h,Function.update]

theorem two {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) (ne : p≠q) (u v : Bool) :
    4*(∑ a : ι → Bool, if a p=u ∨ a q=v then 1 else 0)=3*Fintype.card (ι → Bool) := by
  classical
  let score (a : ι → Bool) : ℕ := if a p=u ∨ a q=v then 1 else 0
  let f := flip p
  let g := flip q
  have localCount (a : ι → Bool) :
      score a+score (f a)+score (g a)+score ((f.trans g) a)=3 := by
    cases ap : a p <;> cases aq : a q <;> cases u <;> cases v <;>
      simp [score,f,g,flip,Function.update,ne,ne.symm,ap,aq]
  have c := sum_congr (s₁:=(univ : Finset (ι → Bool))) rfl (fun a _ => localCount a)
  simp only [sum_add_distrib,Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul] at c
  change 4*(∑ a : ι → Bool,score a)=3*Fintype.card (ι → Bool)
  calc
    _ = (∑ a : ι → Bool,score a)+(∑ a : ι → Bool,score a)+
        (∑ a : ι → Bool,score a)+(∑ a : ι → Bool,score a) := by ring
    _ = _ := by simpa [Nat.mul_comm] using c

/-- Choosing one of two residues per label covers at least three
quarters of sites supplied two distinct half-mass hits apiece. -/
theorem round {ι α : Type*} [Fintype ι] [DecidableEq ι] (S : Finset α)
    (p q : α → ι) (u v : α → Bool) (distinct : ∀ n∈S,p n≠q n) :
    ∃ a : ι → Bool, 3*S.card≤4*(S.filter fun n => a (p n)=u n ∨ a (q n)=v n).card := by
  classical
  by_contra! h
  have strict := sum_lt_sum_of_nonempty (s:=(univ : Finset (ι → Bool))) univ_nonempty
    (f:=fun a => 4*(S.filter fun n => a (p n)=u n ∨ a (q n)=v n).card)
    (g:=fun _ => 3*S.card) (fun a _ => h a)
  have total : (∑ a : ι → Bool,4*(S.filter fun n => a (p n)=u n ∨ a (q n)=v n).card)
      = ∑ _n∈S,3*Fintype.card (ι → Bool) := by
    simp only [card_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [←mul_sum]
    exact two _ _ (distinct n hn) _ _
  rw [total] at strict
  simp [Nat.mul_comm,Nat.mul_left_comm] at strict

end ArrondiDemi687
#print axioms ArrondiDemi687.round
