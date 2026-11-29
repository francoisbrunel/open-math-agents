import CompressionPaquets687
import MaximumAmorti687

namespace ReserveComprimee687
open Finset CompressionPaquets687 Extension687 Transfert687

/-- All residual sites can be completed exactly when a compressed set of
rows saves the required number of singletons. -/
theorem criterion (S P : Finset ℕ) (e j : ℕ) (size : S.card=P.card+e)
    (ej : e≤j) (room : j≤P.card) :
    Completes S P ↔ ∃ A ⊆ P, A.card=j ∧ ∃ a : ℕ → ℕ, j+e ≤ (captured S A a).card := by
  constructor
  · rintro ⟨a,all⟩
    have eqn : captured S P a=S := filter_eq_self.mpr all
    obtain ⟨A,sub,count,hits⟩ := compress S P a 1 e j room (by simp [eqn,size])
    exact ⟨A,sub,count,a,by simpa [min_eq_left ej] using hits⟩
  · rintro ⟨A,sub,count,a,hits⟩
    have incl : captured S A a ⊆ S := filter_subset _ _
    have hS := card_sdiff_add_card_eq_card incl
    have hP := card_sdiff_add_card_eq_card sub
    obtain ⟨b,remaining⟩ := completes_of_card (S:=S \ captured S A a) (P:=P \ A) (by omega)
    refine ⟨fun p => if p∈A then a p else b p,?_⟩
    intro n hn
    by_cases h : n ∈ captured S A a
    · obtain ⟨p,hp,eqn⟩ := (mem_filter.mp h).2
      exact ⟨p,sub hp,by simpa [hp] using eqn⟩
    · obtain ⟨p,hp,eqn⟩ := remaining n (mem_sdiff.mpr ⟨hn,h⟩)
      obtain ⟨inP,out⟩ := mem_sdiff.mp hp
      exact ⟨p,inP,by simpa [out] using eqn⟩

theorem bridge {z x H : ℕ} (zx : z≤x) (a : ℕ → ℕ)
    (close : Completes (survivors z H a) (x.primesLE \ z.primesLE)) :
    H ≤ Erdos687.Y x := by
  obtain ⟨b,bhit⟩ := close
  apply le_Y_of_covered
  refine ⟨fun p => if p≤z then a p else b p,?_⟩
  intro n hn
  by_cases old : ∃ p ∈ z.primesLE, n%p=a p%p
  · obtain ⟨p,hp,h⟩ := old
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p,le.trans zx,pr,by simpa [le,Nat.ModEq] using h⟩
  · have live : n ∈ survivors z H a :=
      mem_filter.mpr ⟨hn,fun p hp h => old ⟨p,hp,h⟩⟩
    obtain ⟨p,hp,h⟩ := bhit n live
    obtain ⟨inP,out⟩ := mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp inP
    have high : ¬ p ≤ z := fun hz => out (Nat.mem_primesLE.mpr ⟨hz,pr⟩)
    exact ⟨p,le,pr,by simpa [high,Nat.ModEq] using h⟩

theorem lower {z x H e : ℕ} (zx : z≤x) (a : ℕ → ℕ)
    (size : (survivors z H a).card=(x.primesLE \ z.primesLE).card+e)
    (room : e≤(x.primesLE \ z.primesLE).card)
    (compressed : ∃ A ⊆ x.primesLE \ z.primesLE, A.card=e ∧
      ∃ b : ℕ → ℕ, 2*e ≤ (captured (survivors z H a) A b).card) :
    H ≤ Erdos687.Y x := by
  apply bridge zx a
  apply (criterion _ _ e e size le_rfl room).mpr
  simpa [two_mul] using compressed

end ReserveComprimee687
#print axioms ReserveComprimee687.criterion
#print axioms ReserveComprimee687.lower
