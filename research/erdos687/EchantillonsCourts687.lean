import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace EchantillonsCourts687
open Finset

variable {α β κ : Type*} [Fintype α] [DecidableEq α]

noncomputable def words (S : Finset α) (m : ℕ) : Finset (Fin m → α) := by
  classical
  exact univ.filter fun f => ∀ i, f i∈S

theorem size (S : Finset α) (m : ℕ) : (words S m).card=S.card^m := by
  classical
  let eqv : ↥(words S m) ≃ (Fin m → ↥S) := {
    toFun := fun f i => ⟨f.val i,(mem_filter.mp f.property).2 i⟩
    invFun := fun f => ⟨fun i => (f i).val,mem_filter.mpr ⟨mem_univ _,fun i => (f i).property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr eqv

private theorem family (A : Finset β) (S : β → Finset α) (m k : ℕ)
    (cap : ∀ a ∈ A, (S a).card≤k) :
    (A.biUnion (fun a => words (S a) m)).card ≤ A.card*k^m := by
  classical
  calc
    _ ≤ ∑ a ∈ A, (words (S a) m).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, k^m := sum_le_sum fun a ha => by
      rw [size]; exact Nat.pow_le_pow_left (cap a ha) _
    _ = _ := by simp

/-- One list of m sites escapes every full-cover set and every decoding
cloud whenever their two power bounds sum to less than the sample space. -/
theorem simultaneous (A : Finset β) (B : Finset κ) (U : β → Finset α) (V : κ → Finset α)
    (m k h : ℕ) (capU : ∀ a ∈ A, (U a).card≤k)
    (capV : ∀ b ∈ B, (V b).card≤h)
    (budget : A.card*k^m+B.card*h^m<(Fintype.card α)^m) :
    ∃ f : Fin m → α, (∀ a∈A, ∃ i, f i∉U a) ∧ (∀ b∈B, ∃ i, f i∉V b) := by
  classical
  let X := A.biUnion fun a => words (U a) m
  let Y := B.biUnion fun b => words (V b) m
  have small : (X ∪ Y).card < (univ : Finset (Fin m → α)).card := by
    have approx := (card_union_le X Y).trans (Nat.add_le_add (family A U m k capU) (family B V m h capV))
    exact approx.trans_lt (by simpa using budget)
  obtain ⟨f,_,out⟩ := exists_mem_notMem_of_card_lt_card small
  have avoid (Z : Finset β) (S : β → Finset α)
      (no : f∉Z.biUnion (fun a => words (S a) m)) (a : β) (ha : a∈Z) :
      ∃ i,f i∉S a := by
    by_contra! all
    exact no (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,all⟩⟩)
  refine ⟨f,avoid A U (fun h => out (mem_union_left Y h)),?_⟩
  intro b hb
  by_contra! all
  exact out (mem_union_right X (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,all⟩⟩))

def decoded (I J P : Finset ℕ) (d : ℕ → ℕ → ℕ) :=
  I.filter fun n => ∃ j∈J, ∀ p∈P, n%p=d p (j%p)

theorem distinguish {w H : ℕ} (width : H≤primorial w)
    (n : ℕ) (hn : n∈Icc 1 H) (m : ℕ) (hm : m∈Icc 1 H)
    (same : ∀ p∈w.primesLE,n%p=m%p) : n=m := by
  have no {a b : ℕ} (lo : a∈Icc 1 H) (hi : b∈Icc 1 H) (lt : a<b)
      (agree : ∀ p∈w.primesLE,a%p=b%p) : False := by
    have dv : primorial w∣b-a := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primesLE.mp hp).2.prime)
        (fun p hp => (show a ≡ b [MOD p] from agree p hp).dvd')
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
    obtain ⟨apos,_⟩ := mem_Icc.mp lo
    obtain ⟨_,btop⟩ := mem_Icc.mp hi
    omega
  rcases lt_trichotomy n m with h|h|h
  · exact (no hn hm h same).elim
  · exact h
  · exact (no hm hn h (fun p hp => (same p hp).symm)).elim

theorem cloud (I J P : Finset ℕ) (d : ℕ → ℕ → ℕ)
    (unique : ∀ n∈I, ∀ m∈I, (∀ p∈P,n%p=m%p) → n=m) :
    (decoded I J P d).card ≤ J.card := by
  classical
  let f (n : ℕ) := if h : n∈decoded I J P d then
      Classical.choose (mem_filter.mp h).2 else 0
  have spec (n : ℕ) (h : n∈decoded I J P d) :
      f n∈J ∧ ∀ p∈P,n%p=d p (f n%p) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (mem_filter.mp h).2
  apply card_le_card_of_injOn f (fun n hn => (spec n hn).1)
  intro n hn m hm eqn
  apply unique n (mem_filter.mp hn).1 m (mem_filter.mp hm).1
  intro p hp
  simpa only [eqn] using ((spec n hn).2 p hp).trans
    (show d p (f n%p)=m%p by rw [eqn,← (spec m hm).2 p hp])

theorem decoder {I J P T : Finset ℕ} (e : ℕ → ℕ) (sub : T⊆I)
    (inside : ∀ n∈T,e n∈J)
    (reflects : ∀ p∈P, ∀ n∈T, ∀ m∈T,e n%p=e m%p → n%p=m%p) :
    ∃ d : ℕ → ℕ → ℕ, T⊆decoded I J P d := by
  classical
  let d (p r : ℕ) := if h : ∃ n∈T,e n%p=r then Classical.choose h % p else 0
  refine ⟨d,fun n hn => mem_filter.mpr ⟨sub hn,e n,inside n hn,?_⟩⟩
  intro p hp
  have ex : ∃ m∈T,e m%p=e n%p := ⟨n,hn,rfl⟩
  obtain ⟨hm,eqn⟩ := Classical.choose_spec ex
  simpa only [d,dif_pos ex] using reflects p hp n hn _ hm eqn.symm

end EchantillonsCourts687
#print axioms EchantillonsCourts687.simultaneous
#print axioms EchantillonsCourts687.cloud
#print axioms EchantillonsCourts687.decoder
#print axioms EchantillonsCourts687.distinguish
