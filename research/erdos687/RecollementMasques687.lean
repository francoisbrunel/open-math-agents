import ReserveComprimee687

namespace RecollementMasques687
open Finset Extension687

def missed (W : Finset ℕ) (p m : ℕ) := W.filter fun n => n%p ≠ m%p
def cost (W : Finset ℕ) (p : ℕ) : ℚ :=
  (∑ m ∈ W, ((missed W p m).card:ℚ))/W.card

theorem select_row (W : Finset ℕ) (p : ℕ) :
    ∃ m : ℕ, ((missed W p m).card:ℚ) ≤ cost W p := by
  classical
  by_cases empty : W=∅
  · exact ⟨0,by simp [empty,missed,cost]⟩
  obtain ⟨m,hm,minimal⟩ := W.exists_min_image (fun n => (missed W p n).card)
    (nonempty_iff_ne_empty.mpr empty)
  refine ⟨m,(le_div_iff₀ (by exact_mod_cast (card_pos.mpr ⟨m,hm⟩ : 0<W.card))).mpr ?_⟩
  have cmp := sum_le_sum (s:=W) (f:=fun _ => ((missed W p m).card:ℚ))
    (g:=fun n => ((missed W p n).card:ℚ)) (fun n hn => by exact_mod_cast minimal n hn)
  simpa [mul_comm] using cmp

/-- A globally coupled nomination may reuse a prime in incompatible
classes. The average within-row disagreement controls how many fresh
prime rows are sufficient to turn this sample into an actual cover. -/
theorem catalogue {H x : ℕ} (P E : Finset ℕ) (W : ℕ → Finset ℕ)
    (inP : P ⊆ x.primesLE) (inE : E ⊆ x.primesLE) (dis : Disjoint P E)
    (every : ∀ n ∈ Icc 1 H, ∃ p ∈ P, n∈W p)
    (budget : (∑ p ∈ P, cost (W p) p) < E.card+1) : H ≤ Erdos687.Y x := by
  classical
  choose row selected using fun p : ℕ => select_row (W p) p
  let bad := (Icc 1 H).filter fun n => ∀ p ∈ P, n%p≠row p%p
  have sub : bad ⊆ P.biUnion (fun p => missed (W p) p (row p)) := by
    intro n hn
    obtain ⟨inside,none⟩ := mem_filter.mp hn
    obtain ⟨p,hp,use⟩ := every n inside
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨use,none p hp⟩⟩
  have ncount := (card_le_card sub).trans card_biUnion_le
  have rc : (bad.card:ℚ) ≤ ∑ p ∈ P, ((missed (W p) p (row p)).card:ℚ) := by exact_mod_cast ncount
  have enough : bad.card ≤ E.card := by
    have lt := (rc.trans (sum_le_sum fun p _ => selected p)).trans_lt budget
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  obtain ⟨extra,hit⟩ := assign_images bad E id enough
  apply Transfert687.le_Y_of_covered
  refine ⟨fun p => if p∈P then row p else extra p,?_⟩
  intro n hn
  by_cases covered : ∃ p ∈ P, n%p=row p%p
  · obtain ⟨p,hp,eqn⟩ := covered
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (inP hp)
    exact ⟨p,le,prime,by simpa [Nat.ModEq,hp] using eqn⟩
  · have hb : n ∈ bad := mem_filter.mpr ⟨hn,fun p hp h => covered ⟨p,hp,h⟩⟩
    obtain ⟨p,hp,h⟩ := hit n hb
    have out : p∉P := fun hP => disjoint_left.mp dis hP hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (inE hp)
    exact ⟨p,le,prime,by simpa [Nat.ModEq,out,show extra p=n from h]⟩

end RecollementMasques687
#print axioms RecollementMasques687.select_row
#print axioms RecollementMasques687.catalogue
