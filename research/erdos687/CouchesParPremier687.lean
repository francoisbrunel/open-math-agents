import Mathlib.Tactic

namespace CouchesParPremier687
open Finset

def cell (B p m a : ℕ) :=
  (range (B+1)).filter fun q => m*q ≡ a [MOD p]

/-- At a fixed multiplier a row of modulus p can see at most one
cofactor in each consecutive block of p values. -/
theorem cell_bound {B p m a : ℕ} (unit : p.Coprime m) :
    (cell B p m a).card ≤ B/p+1 := by
  rw [← card_range (B/p+1)]
  apply card_le_card_of_injOn (fun q => q/p)
  · intro q hq
    have le : q≤B := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le))
  · intro u hu v hv equal
    have residue := Nat.ModEq.cancel_left_of_coprime unit
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    change u/p=v/p at equal
    calc u = u%p+p*(u/p) := (Nat.mod_add_div ..).symm
         _ = v%p+p*(v/p) := by rw [show u%p=v%p from residue,equal]
         _ = v := Nat.mod_add_div .. 

/-- The allowed set of multipliers may differ at each prime. This
bound permits arbitrarily many points from any one allowed layer. -/
theorem capacity (S P : Finset ℕ) (layers : ℕ → Finset ℕ) (a : ℕ → ℕ) (B : ℕ)
    (units : ∀ p ∈ P, ∀ m ∈ layers p, p.Coprime m)
    (covered : ∀ n ∈ S, ∃ p ∈ P, ∃ m ∈ layers p, ∃ q ≤ B,
      n=m*q ∧ n ≡ a p [MOD p]) :
    S.card ≤ ∑ p ∈ P, (layers p).card*(B/p+1) := by
  let row (p m : ℕ) := (cell B p m (a p)).image (fun q => m*q)
  let whole (p : ℕ) := (layers p).biUnion (row p)
  have sub : S ⊆ P.biUnion whole := by
    intro n hn
    obtain ⟨p,hp,m,hm,q,le,rfl,hit⟩ := covered n hn
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨m,hm,mem_image.mpr
      ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hit⟩,rfl⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro p hp
  calc
    (whole p).card ≤ ∑ m ∈ layers p, (row p m).card := card_biUnion_le
    _ ≤ ∑ _ ∈ layers p, (B/p+1) := sum_le_sum fun m hm =>
      card_image_le.trans (cell_bound (units p hp m hm))
    _ = _ := by simp

end CouchesParPremier687
#print axioms CouchesParPremier687.cell_bound
#print axioms CouchesParPremier687.capacity
