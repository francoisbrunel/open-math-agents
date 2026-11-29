import CribleProtege687
import Mathlib.Data.Nat.ModEq

namespace TranslationsProtegees687
open Finset

/-- Each forbidden residue is hit at most N/p+1 times along N
consecutive members of the CRT progression of eligible shifts. -/
theorem frequency (N p W a r : ℕ) (co : p.Coprime W) :
    ((range N).filter fun i => (a+W*i)%p=r%p).card ≤ N/p+1 := by
  calc
    _ ≤ (range (N/p+1)).card := by
      apply card_le_card_of_injOn (fun i : ℕ => i/p)
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
      · intro i hi j hj div
        change i/p = j/p at div
        have same : Nat.ModEq p (a+W*i) (a+W*j) :=
          (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
        have mod : i%p=j%p := Nat.ModEq.cancel_left_of_coprime co
          (Nat.ModEq.add_left_cancel' a same)
        calc
          i = p*(i/p)+i%p := (Nat.div_add_mod i p).symm
          _ = p*(j/p)+j%p := by rw [div,mod]
          _ = j := Nat.div_add_mod j p
    _ = _ := card_range _

/-- A strict global budget on erased rows gives a shift attaining
the integer repair budget, even when erasures are dependent. -/
theorem exists_shift (T P : Finset ℕ) (erased : ℕ → ℕ → Prop) [DecidableRel erased]
    (c : ℕ → ℕ) (budget : ℕ)
    (small : (∑ p ∈ P, (T.filter fun t => erased t p).card*c p) < T.card*(budget+1)) :
    ∃ t ∈ T, (∑ p ∈ P, if erased t p then c p else 0) ≤ budget := by
  by_contra! large
  have low := sum_le_sum (s:=T) (f:=fun _ => budget+1)
    (g:=fun t => ∑ p ∈ P, if erased t p then c p else 0) large
  rw [CribleProtege687.loss_sum] at low
  simp only [sum_const, nsmul_eq_mul] at low
  exact (not_lt_of_ge (by simpa using low)) small

end TranslationsProtegees687

#print axioms TranslationsProtegees687.frequency
#print axioms TranslationsProtegees687.exists_shift
