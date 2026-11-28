import Mathlib.Tactic

namespace DenominateurAncre687
noncomputable section

def row (a v : ℝ) (F : ℝ → ℝ) (x : ℝ) := F x + a*F (x-v)
def sieve (a : ℝ → ℝ) : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], F => F
  | p :: ps, F => row (a p) (Real.log p) (sieve a ps F)

def base (p : ℝ) := 1/(p-1)
def extra (p : ℝ) := 1/(p-2)
def doubleRow (p : ℝ) := 2/(p-2)

private theorem preserves {a v : ℝ} (ha : 0 ≤ a) {F G : ℝ → ℝ} (h : ∀ x, F x ≤ G x) (x : ℝ) :
    row a v F x ≤ row a v G x :=
  add_le_add (h x) (mul_le_mul_of_nonneg_left (h _) ha)

private theorem monotonic (ps : List ℝ) (a : ℝ → ℝ) (ha : ∀ p ∈ ps, 0 ≤ a p)
    {F : ℝ → ℝ} (h : Monotone F) : Monotone (sieve a ps F) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    have tail := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    intro x y order
    exact add_le_add (tail order) (mul_le_mul_of_nonneg_left
      (tail (sub_le_sub_right order _)) (ha p (by simp)))

private theorem commute (a : ℝ → ℝ) (ps : List ℝ) (c u : ℝ) (F : ℝ → ℝ) :
    row c u (sieve a ps F) = sieve a ps (row c u F) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext x
    change row c u (row _ _ _) x = row _ _ (sieve a ps (row c u F)) x
    rw [← ih]
    simp only [row,show x-u-Real.log p=x-Real.log p-u by ring]
    ring

private theorem local_gain (p : ℝ) (hp : 2 < p) {F : ℝ → ℝ} (h : Monotone F) (x : ℝ) :
    row (extra p) (Real.log p) (row (base p) (Real.log p) F) x ≤ row (doubleRow p) (Real.log p) F x := by
  have l : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have shift := h (show x-Real.log p-Real.log p ≤ x-Real.log p by linarith)
  have coefficient : base p + extra p + extra p*base p = doubleRow p := by
    dsimp [base,extra,doubleRow]
    field_simp [show p-1 ≠ 0 by linarith,show p-2 ≠ 0 by linarith]
    ring
  have pos : 0 ≤ extra p * base p := mul_nonneg (div_nonneg zero_le_one (by linarith : 0≤p-2))
    (div_nonneg zero_le_one (by linarith : 0≤p-1))
  dsimp only [row]
  rw [← coefficient]
  linarith only [mul_le_mul_of_nonneg_left shift pos]

/-- All extra exclusions can be convolved with the full single-row
baseline. This inequality holds at each cutoff for every monotone input. -/
theorem convolution (ps : List ℝ) (hp : ∀ p ∈ ps, 2<p) (F : ℝ → ℝ) (h : Monotone F) (x : ℝ) :
    sieve extra ps (sieve base ps F) x ≤ sieve doubleRow ps F x := by
  induction ps generalizing x with
  | nil => exact le_rfl
  | cons p ps ih =>
    have pgt := hp p (by simp)
    have rest : ∀ q ∈ ps, 2<q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have m := monotonic ps doubleRow (fun q hq => by
      have := rest q hq
      dsimp [doubleRow]; positivity) h
    have ep : 0 ≤ extra p := div_nonneg zero_le_one (by linarith : 0≤p-2)
    have bp : 0 ≤ base p := div_nonneg zero_le_one (by linarith : 0≤p-1)
    change row _ _ (sieve extra ps (row (base p) (Real.log p) (sieve base ps F))) x ≤ _
    rw [← commute]
    exact (preserves ep (preserves bp (ih rest)) x).trans (local_gain p pgt m x)

theorem affine (ps : List ℝ) (hp : ∀ p ∈ ps, 2<p) (x : ℝ) :
    sieve extra ps id x =
      ((ps.map fun p => 1+extra p).prod) *
      (x-(ps.map fun p => Real.log p/(p-1)).sum) := by
  induction ps generalizing x with
  | nil => simp [sieve]
  | cons p ps ih =>
    have pg := hp p (by simp)
    have rest : ∀ q ∈ ps, 2<q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [sieve,row,ih rest,List.map_cons,List.prod_cons,List.sum_cons]
    dsimp [extra]
    field_simp [show p-1 ≠ 0 by linarith,show p-2 ≠ 0 by linarith]
    ring

end
end DenominateurAncre687
#print axioms DenominateurAncre687.convolution
#print axioms DenominateurAncre687.affine
