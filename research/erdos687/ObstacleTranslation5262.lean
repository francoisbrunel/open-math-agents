import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorial.Basic

namespace ObstacleTranslation5262
open Finset

/-- CRT representative of the archived 5261-site certificate. -/
def anchor : ℕ := 0x3997451d0e0ad543b1f166dcc720dfffe9b0bbeb5755d4282bb2dcf7f52134e960d05642dfbab07deed7cf03281582bfbe689b687bc4e828416ffaeb351fc01c885b27d189e694d66f60a06df1ae2a999b8df3f76a6738c7dbca188a0c797ae72d055213bb67347bf0ff39ae4a23b8c362c7c876d60c913074137461906109a0ad2c042858251befe43457318456bba3e5e5d5746bba80f5a0c492e24bacecd09ce41aaf3dabc007ac447bf1508424af5540a11805d156cd425126df198da14df007eb6111056b3047cdef21f642089463fb4265f7

private def hits (n k : ℕ) : Finset ℕ :=
  (Nat.gcd (anchor + k - n) (Nat.factorial 1223)).primeFactors

private theorem mem_hits {n k p : ℕ} (below : n ≤ anchor + k) (hp : p ∈ Nat.primesLE 1223)
    (match' : n % p = (anchor+k) % p) : p ∈ hits n k := by
  obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp hp
  have dv := (Nat.modEq_iff_dvd' below).mp (show n ≡ anchor+k [MOD p] from match')
  exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_gcd dv (Nat.dvd_factorial prime.pos bound),
    (Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos 1223)).ne'⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem row1 : hits 1 0 = {2} ∧ hits 1 1 = ∅ := by decide +kernel
private theorem row2 : hits 2 0 = {3} ∧ hits 2 1 = {2} := by decide +kernel
private theorem row102 : hits 102 0 = {7} ∧ hits 102 1 = {2,3} := by decide +kernel
private theorem row234 : hits 234 0 = {5} ∧ hits 234 1 = {2,3} := by decide +kernel
private theorem row246 : hits 246 0 = {17} ∧ hits 246 1 = {2,3,31} := by decide +kernel
private theorem row276 : hits 276 0 = {31} ∧ hits 276 1 = {2,3} := by decide +kernel
private theorem row300 : hits 300 0 = {41} ∧ hits 300 1 = {2,3,5} := by decide +kernel
private theorem row5262 : hits 5262 0 = ∅ ∧ hits 5262 1 = {2,3,7,17,41} := by decide +kernel

/-- For each prime independently, allow either its original class or its
unit shift. Eight sites already rule out a cover by all such mixtures. -/
theorem obstruction (shift : ℕ → Bool) :
    ¬ ∀ n ∈ ({1,2,102,234,246,276,300,5262} : Finset ℕ), ∃ p ∈ Nat.primesLE 1223,
      n % p = (anchor + (if shift p then 1 else 0)) % p := by
  intro cover
  have alternative (n : ℕ) (hn : n ∈ ({1,2,102,234,246,276,300,5262} : Finset ℕ)) :
      (∃ p ∈ hits n 0, shift p = false) ∨ (∃ p ∈ hits n 1, shift p = true) := by
    obtain ⟨p,hp,hit⟩ := cover n hn
    have bound : 5262 ≤ anchor := by decide +kernel
    have small : n ≤ 5262 := by
      simp only [mem_insert,mem_singleton] at hn
      omega
    cases hb : shift p with
    | false => exact Or.inl ⟨p,mem_hits (by omega) hp (by simpa [hb] using hit),hb⟩
    | true => exact Or.inr ⟨p,mem_hits (by omega) hp (by simpa [hb] using hit),hb⟩
  have c1 := alternative 1 (by decide)
  simp [row1.1,row1.2] at c1
  have c2 := alternative 2 (by decide)
  simp [row2.1,row2.2] at c2
  have c102 := alternative 102 (by decide)
  simp [row102.1,row102.2] at c102
  have c234 := alternative 234 (by decide)
  simp [row234.1,row234.2] at c234
  have c246 := alternative 246 (by decide)
  simp [row246.1,row246.2] at c246
  have c276 := alternative 276 (by decide)
  simp [row276.1,row276.2] at c276
  have c300 := alternative 300 (by decide)
  simp [row300.1,row300.2] at c300
  have c5262 := alternative 5262 (by decide)
  simp [row5262.1,row5262.2] at c5262
  grind

end ObstacleTranslation5262
#print axioms ObstacleTranslation5262.obstruction

