import InverseNatif687

namespace CheminDeTranslation687
open Finset

/-- Independent witnesses for keeping each site and shifting each site
one place to the right give a directed relation on the prime labels. -/
def step (H : ℕ) (f g : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∃ n ∈ Icc 2 H, f n = p ∧ g (n-1) = q

def witnesses (x H : ℕ) (a f : ℕ → ℕ) : Prop :=
  ∀ n ∈ Icc 1 H, f n ∈ x.primesLE ∧ n ≡ a (f n) [MOD f n]

/-- When the last witness cannot reach the first, shifting exactly the
reachable prime classes to the right extends the interval by one. -/
theorem extend_of_no_path {x H : ℕ} (positive : 0 < H) (a f g : ℕ → ℕ)
    (old : witnesses x H a f) (shift : witnesses x H a g)
    (cut : ¬ Relation.ReflTransGen (step H f g) (g H) (f 1)) :
    Green46.IsCoveredByResidues x (H+1) := by
  classical
  let S := Relation.ReflTransGen (step H f g) (g H)
  refine ⟨fun p => if S p then a p + 1 else a p, ?_⟩
  intro n hn
  obtain ⟨lo,up⟩ := mem_Icc.mp hn
  by_cases keep : n ≤ H ∧ ¬ S (f n)
  · obtain ⟨pr,hit⟩ := old n (mem_Icc.mpr ⟨lo,keep.1⟩)
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp pr
    exact ⟨f n,bound,prime,by simpa [keep.2] using hit⟩
  · have interior : 2 ≤ n := by
      by_contra! small
      have one : n = 1 := by omega
      subst n
      exact keep ⟨positive,cut⟩
    have prev : n-1 ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨pr,hit⟩ := shift (n-1) prev
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp pr
    have marked : S (g (n-1)) := by
      by_cases last : n-1 = H
      · rw [last]
      · have small : n ≤ H := by omega
        have reach : S (f n) := by by_contra h; exact keep ⟨small,h⟩
        exact reach.tail ⟨n,mem_Icc.mpr ⟨interior,small⟩,rfl,rfl⟩
    refine ⟨g (n-1),bound,prime,?_⟩
    simpa [marked,Nat.sub_add_cancel lo] using hit.add_right 1

/-- A genuine maximizing cover forces this path for every independent
pair of witness selections, even at multiply covered positions. -/
theorem path_at_maximum {x : ℕ} (positive : 0 < Erdos687.Y x) (a f g : ℕ → ℕ)
    (old : witnesses x (Erdos687.Y x) a f) (shift : witnesses x (Erdos687.Y x) a g) :
    Relation.ReflTransGen (step (Erdos687.Y x) f g) (g (Erdos687.Y x)) (f 1) := by
  by_contra cut
  have := Transfert687.le_Y_of_covered (extend_of_no_path positive a f g old shift cut)
  omega

end CheminDeTranslation687
#print axioms CheminDeTranslation687.extend_of_no_path
#print axioms CheminDeTranslation687.path_at_maximum
