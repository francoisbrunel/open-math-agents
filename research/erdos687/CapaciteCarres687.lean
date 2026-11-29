import QuatreCoins687
import BudgetPaires687

namespace CapaciteCarres687
open Finset QuatreCoins687 ComposantesTardives687

/-- Any two classes that both meet their designated square intersect
at the corner obtained by combining the respective coordinates. -/
theorem cross (t c p q a b : ℕ)
    (ha : ∃ i j, corner t c p q i j%p=a%p)
    (hb : ∃ i j, corner t c p q i j%q=b%q) :
    ∃ i j, corner t c p q i j%p=a%p ∧ corner t c p q i j%q=b%q := by
  obtain ⟨i,j,h⟩ := ha
  obtain ⟨k,l,g⟩ := hb
  refine ⟨k,j,?_,?_⟩
  · cases i <;> cases j <;> cases k <;> simpa [corner,Nat.add_mod,Nat.mul_mod] using h
  · cases j <;> cases k <;> cases l <;> simpa [corner,Nat.add_mod,Nat.mul_mod] using g

theorem capacity (T : Finset ℕ) (t c p q a b : ℕ)
    (corners : ∀ i j, corner t c p q i j∈T)
    (pcap : (row T p a).card≤2) (qcap : (row T q b).card≤2)
    (doubleP : 2≤(row T p a).card → ∃ i j, corner t c p q i j%p=a%p)
    (doubleQ : 2≤(row T q b).card → ∃ i j, corner t c p q i j%q=b%q) :
    (row T p a ∪ row T q b).card≤3 := by
  have identity := card_union_add_card_inter (row T p a) (row T q b)
  by_cases hp : 2≤(row T p a).card
  · by_cases hq : 2≤(row T q b).card
    · obtain ⟨i,j,x,y⟩ := cross _ _ _ _ _ _ (doubleP hp) (doubleQ hq)
      have nonempty : (row T p a ∩ row T q b).Nonempty :=
        ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨corners i j,x⟩,mem_filter.mpr ⟨corners i j,y⟩⟩⟩
      have pos := card_pos.mpr nonempty
      omega
    · omega
  · omega

end CapaciteCarres687
#print axioms CapaciteCarres687.capacity
