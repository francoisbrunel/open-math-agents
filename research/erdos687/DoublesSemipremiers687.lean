import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic

namespace DoublesSemipremiers687
open Finset

def Rough (z t : ℕ) := ∀ r, r.Prime → r ∣ t → z < r

theorem owners {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    r ∣ p*q ↔ r=p ∨ r=q := by
  rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp, Nat.prime_dvd_prime_iff_eq hr hq]

theorem survives {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pz : z<p) (qz : z<q) : Rough z (p*q) := by
  intro r hr hd
  rcases (owners hp hq hr).mp hd with rfl | rfl <;> assumption

/-- Every nontrivial cofactor below the square threshold of a rough site is prime. -/
theorem cofactor {p k z : ℕ} (rough : Rough z (p*k)) (large : 1<k)
    (small : k < (z+1)^2) : k.Prime := by
  by_contra composite
  have hr := Nat.minFac_prime (by omega : k≠1)
  have hz := rough _ hr (dvd_trans (Nat.minFac_dvd k) (dvd_mul_left k p))
  have hs := Nat.minFac_sq_le_self (by omega : 0<k) composite
  have he : z+1 ≤ k.minFac := by omega
  have h := Nat.pow_le_pow_left he 2
  omega

abbrev Entry := Finset ℕ × Finset ℕ
def stock : List Entry → Finset ℕ
  | [] => ∅
  | e :: es => e.1 ∪ stock es
def valid : List Entry → Prop
  | [] => True
  | e :: es => e.2 ⊆ stock es ∧ valid es
def credit : List Entry → ℕ
  | [] => 0
  | e :: es => (e.1 ∩ e.2).card + credit es
def load : List Entry → ℕ
  | [] => 0
  | e :: es => e.1.card + load es

/-- In a forest order, the parent row is already present. The same
inequality permits any previously covered set as the parent. -/
theorem union_bound (es : List Entry) (ok : valid es) :
    (stock es).card + credit es ≤ load es := by
  induction es with
  | nil => simp [stock,credit,load]
  | cons e es ih =>
    obtain ⟨sub,tail⟩ := ok
    have small : e.1 ∩ e.2 ⊆ e.1 ∩ stock es := fun n hn =>
      mem_inter.mpr ⟨(mem_inter.mp hn).1,sub (mem_inter.mp hn).2⟩
    have h := card_le_card small
    have eqn := card_union_add_card_inter e.1 (stock es)
    have prev := ih tail
    simp only [stock,credit,load]
    omega

theorem sparse_budget (es : List Entry)
    (single : ∀ e∈es, (e.1 ∩ e.2).card ≤ 1) : credit es ≤ es.length := by
  induction es with
  | nil => simp [credit]
  | cons e es ih =>
    have head := single e (by simp)
    have tail := ih (fun v hv => single v (by simp [hv]))
    simp only [credit,List.length_cons]
    omega

end DoublesSemipremiers687
#print axioms DoublesSemipremiers687.owners
#print axioms DoublesSemipremiers687.survives
#print axioms DoublesSemipremiers687.cofactor
#print axioms DoublesSemipremiers687.union_bound
#print axioms DoublesSemipremiers687.sparse_budget
