import GrillesBande687
import Mathlib.Tactic

namespace EnergiePairesTardives687
open Finset

def row (T : Finset ℕ) (a p : ℕ) := T.filter fun n => n%p=a%p

/-- Above the square root, an ordered pair of distinct sites belongs
to at most one selected prime row, including for adaptively chosen residues. -/
theorem disjoint_pairs {T P : Finset ℕ} (a : ℕ → ℕ) {H : ℕ}
    (inI : ∀ n∈T, n≤H) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P, ∀ q∈P, p≠q → H<p*q) :
    (P : Set ℕ).PairwiseDisjoint (fun p => (row T (a p) p).offDiag) := by
  intro p hp q hq ne
  apply disjoint_left.mpr
  intro z zp zq
  obtain ⟨xp,yp,xy⟩ := mem_offDiag.mp zp
  obtain ⟨xq,yq,_⟩ := mem_offDiag.mp zq
  obtain ⟨hx,px⟩ := mem_filter.mp xp
  obtain ⟨hy,py⟩ := mem_filter.mp yp
  exact xy (GrillesBande687.short_injective ((Nat.coprime_primes (prime _ hp) (prime _ hq)).mpr ne)
    (large _ hp _ hq ne) T inI z.1 hx z.2 hy (px.trans py.symm)
    ((mem_filter.mp xq).2.trans (mem_filter.mp yq).2.symm))

def edges (T P : Finset ℕ) :=
  T.offDiag.filter fun e => ∃ p ∈ P, e.1%p=e.2%p

theorem product_pairs (T : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ T,w n)^2 - ∑ n ∈ T,(w n)^2 =
      ∑ e ∈ T.offDiag,w e.1*w e.2 := by
  classical
  have sep := sum_sdiff (f:=fun e : ℕ×ℕ => w e.1*w e.2)
    (show T.diag⊆T×ˢT by intro e he; obtain ⟨h,eq⟩ := mem_diag.mp he; exact mem_product.mpr ⟨h,eq ▸ h⟩)
  have off : (T×ˢT)\T.diag=T.offDiag := by ext e; simp [mem_offDiag,mem_diag]; tauto
  rw [off,sum_product] at sep
  have diag : (∑ e ∈ T.diag,w e.1*w e.2) = ∑ n ∈ T,(w n)^2 := by
    simp [Finset.diag,pow_two]
  rw [diag] at sep
  simp only [←mul_sum,←sum_mul,←pow_two] at sep
  linarith

/-- Subtract one site of maximum permitted weight before summing
squared row gains. Pair collisions replace the unrestricted diagonal. -/
theorem trimmed {T P : Finset ℕ} (a : ℕ → ℕ) (w : ℕ → ℝ) (cap : ℝ) {H : ℕ}
    (inI : ∀ n∈T, n≤H) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P, ∀ q∈P, p≠q → H<p*q)
    (cap0 : 0≤cap) (weights : ∀ n∈T, 0≤w n ∧ w n≤cap) :
    (∑ p ∈ P,(max 0 ((∑ n ∈ row T (a p) p,w n)-cap))^2) ≤
      ∑ e ∈ edges T P,w e.1*w e.2 := by
  classical
  let R (p : ℕ) := row T (a p) p
  have sub (p) : R p⊆T := filter_subset _ _
  have pos {p} {e : ℕ×ℕ} (he : e∈(R p).offDiag) :
      0≤w e.1*w e.2 := by
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
    exact mul_nonneg (weights _ (sub p hx)).1 (weights _ (sub p hy)).1
  have each (p : ℕ) : (max 0 ((∑ n ∈ R p,w n)-cap))^2 ≤
      ∑ e ∈ (R p).offDiag,w e.1*w e.2 := by
    by_cases low : (∑ n ∈ R p,w n)≤cap
    · rw [max_eq_left (by linarith),zero_pow (by decide : 2≠0)]
      exact sum_nonneg fun e he => pos he
    · rw [max_eq_right (by linarith),←product_pairs]
      have sq : (∑ n ∈ R p,(w n)^2) ≤ cap*∑ n ∈ R p,w n := by
        rw [mul_sum]
        apply sum_le_sum
        intro n hn
        obtain ⟨hp,hm⟩ := weights n (sub p hn)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hm hp
      nlinarith [mul_nonneg cap0 (sub_nonneg.mpr (le_of_not_ge low))]
  calc
    _ ≤ ∑ p ∈ P,∑ e ∈ (R p).offDiag,w e.1*w e.2 := sum_le_sum fun p _ => each p
    _ = ∑ e ∈ P.biUnion (fun p => (R p).offDiag),w e.1*w e.2 :=
      (sum_biUnion (disjoint_pairs a inI prime large)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨p,hp,ep⟩ := mem_biUnion.mp he
        obtain ⟨x,y,ne⟩ := mem_offDiag.mp ep
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub p x,sub p y,ne⟩,p,hp,
          (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm⟩
      · intro e he _
        obtain ⟨x,y,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
        exact mul_nonneg (weights _ x).1 (weights _ y).1

end EnergiePairesTardives687
#print axioms EnergiePairesTardives687.trimmed
