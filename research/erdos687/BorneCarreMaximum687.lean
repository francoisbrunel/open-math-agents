import ListesDenses687
import TemoinCarre687

namespace BorneCarreMaximum687
open Finset PrefixePrescrit687

def multiplicity (x : ℕ) (a : ℕ → ℕ) (n : ℕ) :=
  (x.primesLE.filter fun p => n%p=a p%p).card

def feature (p : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℚ :=
  if n%p=a p%p then -1 else 1/((p:ℚ)-1)

def raw (x d : ℕ) (z : ℕ → ℚ) : ℚ :=
  ∑ S ∈ x.primesLE.powerset.filter (fun S => S.card≤d), ∏ p ∈ S, z p

def reference (x d : ℕ) : ℚ := raw x d (fun p => 1/((p:ℚ)-1))

theorem reference_pos (x d : ℕ) : 0 < reference x d := by
  unfold reference raw
  apply sum_pos'
  · intro S hS
    have sub := mem_powerset.mp (mem_filter.mp hS).1
    apply prod_nonneg
    intro p hp
    have tp := (Nat.mem_primesLE.mp (sub hp)).2.two_le
    have bound : (2:ℚ) ≤ p := by exact_mod_cast tp
    exact div_nonneg (by norm_num) (by linarith)
  · exact ⟨∅,by simp,by simp⟩

theorem raw_zero {x : ℕ} (d : ℕ) (a : ℕ → ℕ) (n : ℕ)
    (zero : multiplicity x a n=0) :
    raw x d (fun p => feature p a n)=reference x d := by
  unfold reference raw
  apply sum_congr rfl
  intro S hS
  apply prod_congr rfl
  intro p hp
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  have miss : n%p≠a p%p := fun hit => (Nat.ne_of_gt
    (card_pos.mpr ⟨p,mem_filter.mpr ⟨sub hp,hit⟩⟩ : 0 < multiplicity x a n)) zero
  simp [feature,miss]

theorem covered_positive {x H : ℕ} {a : ℕ → ℕ} (covered : Covers x H a) :
    ∀ n ∈ Icc 1 H, 0 < multiplicity x a n := by
  intro n hn
  obtain ⟨p,hp,pr,hit⟩ := covered n hn
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp,pr⟩,hit⟩⟩

/-- The catalogue maximum itself is bounded if all legal profiles in a
normalizing box satisfy a strict discrepancy estimate at height H. -/
theorem upper (x H K : ℕ) (F : ℕ → Finset ℕ)
    (room : (∑ p ∈ x.primesLE, (F p).card*(K/p+1)) < K+1)
    (test : ∀ a : ℕ → ℕ, (∀ p ∈ x.primesLE, a p%p ∉ F p) →
      ∃ f : ℕ → ℚ, ∃ m e : ℚ, e < m ∧
      (∀ n ∈ Icc 1 H, multiplicity x a n=0 → f n=1) ∧
      m-(∑ n ∈ Icc 1 H, (1-(multiplicity x a n:ℚ))*(f n)^2) ≤ e) :
    Erdos687.Y x < H+K := by
  by_contra! big
  obtain ⟨a,legal,covers⟩ := ListesDenses687.normalized_maximum x K F room
  obtain ⟨f,m,e,margin,unit,estimate⟩ := test a legal
  obtain ⟨n,hn,zero⟩ := TemoinCarre687.escape _ _ f m e unit margin estimate
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have positive := covered_positive covers n (mem_Icc.mpr ⟨lo,by omega⟩)
  omega

theorem upper_explicit (x H K d : ℕ) (F : ℕ → Finset ℕ) (m e : ℚ)
    (room : (∑ p ∈ x.primesLE, (F p).card*(K/p+1)) < K+1)
    (margin : e < m)
    (test : ∀ a : ℕ → ℕ, (∀ p ∈ x.primesLE, a p%p ∉ F p) →
      m-(∑ n ∈ Icc 1 H, (1-(multiplicity x a n:ℚ))*
        (raw x d (fun p => feature p a n)/reference x d)^2) ≤ e) :
    Erdos687.Y x < H+K := by
  apply upper x H K F room
  intro a legal
  refine ⟨_,m,e,margin,?_,test a legal⟩
  intro n _ zero
  simp [raw_zero d a n zero,(reference_pos x d).ne']

end BorneCarreMaximum687
#print axioms BorneCarreMaximum687.upper
#print axioms BorneCarreMaximum687.upper_explicit
