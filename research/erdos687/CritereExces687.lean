import InverseNatif687

namespace CritereExces687
open Finset

def load (U : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : ℝ :=
  ((U.filter (fun n => n%p=a p%p)).card : ℝ)

/-- Every individual test set missed by the early rows must exhibit
the indicated signed excess if the interval is covered. -/
theorem necessary {x y H : ℕ} (a : ℕ → ℕ) (U : Finset ℕ) (ref : ℕ → ℝ)
    (inside : U ⊆ Icc 1 H)
    (early : ∀ n∈U, ∀ p∈y.primesLE, n%p≠a p%p)
    (covered : ∀ n∈Icc 1 H, ∃ p≤x, p.Prime ∧ n%p=a p%p) :
    (U.card:ℝ)-(∑ p ∈ x.primesLE \ y.primesLE, ref p) ≤
      ∑ p ∈ x.primesLE \ y.primesLE, (load U a p-ref p) := by
  let R := x.primesLE \ y.primesLE
  let row p := U.filter (fun n => n%p=a p%p)
  have sub : U ⊆ R.biUnion row := by
    intro n hn
    obtain ⟨p,hp,prime,hit⟩ := covered n (inside hn)
    exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp,prime⟩,
      fun h => early n hn p h hit⟩,mem_filter.mpr ⟨hn,hit⟩⟩
  have cost : U.card ≤ ∑ p ∈ R, (row p).card :=
    (card_le_card sub).trans card_biUnion_le
  rw [sum_sub_distrib]
  apply sub_le_sub_right
  unfold load
  exact_mod_cast cost

/-- To get an unrestricted upper bound, one low-excess test is
enough for each assignment. A zero reference on the terminal band
charges ordinary terminal hits at their actual full cost. -/
theorem upper {x y H : ℕ}
    (low : ∀ a : ℕ → ℕ, ∃ (U : Finset ℕ) (ref : ℕ → ℝ),
      U ⊆ Icc 1 H ∧ (∀ n∈U, ∀ p∈y.primesLE, n%p≠a p%p) ∧
      (∑ p ∈ x.primesLE \ y.primesLE, (load U a p-ref p)) <
        (U.card:ℝ)-(∑ p ∈ x.primesLE \ y.primesLE, ref p)) : Erdos687.Y x < H := by
  by_contra! h
  obtain ⟨a,cover⟩ := Extension687.optimal_cover x
  obtain ⟨U,ref,hi,miss,bad⟩ := low a
  apply bad.not_ge (necessary a U ref hi miss ?_)
  intro n hn
  obtain ⟨lo,up⟩ := mem_Icc.mp hn
  exact cover n (mem_Icc.mpr ⟨lo,up.trans h⟩)

end CritereExces687
#print axioms CritereExces687.necessary
#print axioms CritereExces687.upper
