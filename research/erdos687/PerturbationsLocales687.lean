import AncresLocales687
import InverseNatif687

namespace PerturbationsLocales687
open Finset

def holes (x : ℕ) (I : Finset ℕ) (a : ℕ → ℕ) :=
  I.filter fun n => ∀ p ∈ x.primesLE, ¬ n ≡ a p [MOD p]

def changed (x : ℕ) (a b : ℕ → ℕ) :=
  x.primesLE.filter fun p => ¬ a p ≡ b p [MOD p]

/-- For every point lost by changing profiles, the new class covers it
at a changed prime. In the old profile it still avoids all other rows.
The progression sieve can therefore be used without deleting the other
changed primes from its denominator. -/
theorem loss (x : ℕ) (I : Finset ℕ) (a b : ℕ → ℕ) :
    ((holes x I a) \ (holes x I b)).card ≤
      ∑ p ∈ changed x a b, ((holes x I a).filter fun n => n ≡ b p [MOD p]).card := by
  classical
  let F (p : ℕ) := (holes x I a).filter fun n => n ≡ b p [MOD p]
  apply (card_le_card (t := (changed x a b).biUnion F) ?_).trans card_biUnion_le
  intro n hn
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
  obtain ⟨hi,avoid⟩ := mem_filter.mp ha
  have ex : ¬ ∀ p ∈ x.primesLE, ¬ n ≡ b p [MOD p] := fun h => hb (mem_filter.mpr ⟨hi,h⟩)
  push Not at ex
  obtain ⟨p,hp,hit⟩ := ex
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,fun eq => avoid p hp (hit.trans eq.symm)⟩,
    mem_filter.mpr ⟨ha,hit⟩⟩

/-- An actual maximizer must pay the lost-hole count on every
interval inside [1,Y x], against every comparison profile. -/
theorem at_maximum (x : ℕ) :
    ∃ b : ℕ → ℕ, ∀ I ⊆ Icc 1 (Erdos687.Y x), ∀ a : ℕ → ℕ,
      (holes x I a).card ≤
        ∑ p ∈ changed x a b, ((holes x I a).filter fun n => n ≡ b p [MOD p]).card := by
  obtain ⟨b,cover⟩ := Extension687.optimal_cover x
  refine ⟨b,?_⟩
  intro I sub a
  have h : holes x I b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hi,avoid⟩ := mem_filter.mp hn
    obtain ⟨p,le,pr,hit⟩ := cover n (sub hi)
    exact avoid p (Nat.mem_primesLE.mpr ⟨le,pr⟩) hit
  simpa [h] using loss x I a b

/-- The midpoint of two anchors at distance two survives every
choice between them, including independently varying choices by prime. -/
theorem midpoint (x A : ℕ) (I : Finset ℕ) (inside : A+1 ∈ I) (a : ℕ → ℕ)
    (choice : ∀ p ∈ x.primesLE, a p ≡ A [MOD p] ∨ a p ≡ A+2 [MOD p]) :
    A+1 ∈ holes x I a := by
  apply mem_filter.mpr
  refine ⟨inside,?_⟩
  intro p hp hit
  have large := (Nat.mem_primesLE.mp hp).2.two_le
  rcases choice p hp with first|second
  · have near := hit.trans first
    have eq : 1 ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' A (by simpa using near)
    have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp eq)
    omega
  · have near := (hit.trans second).symm
    have eq : 1 ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' (A+1) (by
      simpa [Nat.add_assoc] using near)
    have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp eq)
    omega

end PerturbationsLocales687
#print axioms PerturbationsLocales687.loss
#print axioms PerturbationsLocales687.at_maximum
#print axioms PerturbationsLocales687.midpoint
