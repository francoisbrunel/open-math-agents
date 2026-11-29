import ProduitsDePaires687
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Algebra.BigOperators.Associated

namespace ProduitsSansClasse687
open Finset

def exposed (V P : Finset ℕ) (a : ℕ → ℕ) (b d : ℕ) : Finset (Finset ℕ) :=
  (V.powersetCard d).filter fun A => ∀ p ∈ P, ¬ b + (∏ u ∈ A, u) ≡ a p [MOD p]

/-- A fixed face whose factors are units has at most one covered extension
per chosen prime, even when the selected primes depend on the assignment. -/
private theorem extensions (V P B : Finset ℕ) (a : ℕ → ℕ) (b : ℕ)
    (unit : ∀ p ∈ P, p.Coprime (∏ u ∈ B, u))
    (sep : ∀ p ∈ P, ∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD p] → i=j) :
    ((V \ B).filter fun i => ∃ p ∈ P, b + (∏ u ∈ B, u)*i ≡ a p [MOD p]).card ≤ P.card := by
  classical
  let X := (V \ B).filter fun i => ∃ p ∈ P, b + (∏ u ∈ B, u)*i ≡ a p [MOD p]
  have get (i : ↥X) := (mem_filter.mp i.property).2
  choose f hf using get
  let owner (i : ↥X) : ↥P := ⟨f i, (hf i).1⟩
  have inj : Function.Injective owner := by
    intro i j h
    have e : f i = f j := congrArg Subtype.val h
    have same := (hf i).2.trans (by simpa only [e] using (hf j).2.symm :
      a (f i) ≡ b + (∏ u ∈ B, u)*j.val [MOD f i])
    apply Subtype.ext
    exact sep _ (hf i).1 _ (mem_sdiff.mp (mem_filter.mp i.property).1).1 _
      (mem_sdiff.mp (mem_filter.mp j.property).1).1
      (Nat.ModEq.cancel_left_of_coprime (unit _ (hf i).1) (Nat.ModEq.add_left_cancel' b same))
  simpa using Fintype.card_le_of_injective owner inj

/-- Count all missed products, keeping the larger bound when the selected
primes are outside the factors. Products are indexed by subsets of size d+1. -/
theorem face_count (V P : Finset ℕ) (a : ℕ → ℕ) (b d : ℕ)
    (vs : ∀ u ∈ V, Nat.Prime u) (ps : ∀ p ∈ P, Nat.Prime p)
    (sep : ∀ p ∈ P, ∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD p] → i=j) :
    (V \ P).card.choose d * (V.card-P.card-d) ≤ (exposed V P a b (d+1)).card*(d+1) := by
  classical
  let F := (V \ P).powersetCard d
  let E := exposed V P a b (d+1)
  have low (B : Finset ℕ) (hB : B ∈ F) :
      V.card-P.card-d ≤ (E.bipartiteAbove (fun f e : Finset ℕ => f ⊆ e) B).card := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hB
    have bv : B ⊆ V := sub.trans sdiff_subset
    let bad := (V \ B).filter fun i => ∃ p ∈ P, b+(∏ u ∈ B, u)*i ≡ a p [MOD p]
    have size : bad.card ≤ P.card := extensions V P B a b (by
      intro p hp
      apply Nat.coprime_prod_right_iff.mpr
      intro u hu
      exact (Nat.coprime_primes (ps p hp) (vs u (bv hu))).mpr
        (fun eq => (mem_sdiff.mp (sub hu)).2 (eq ▸ hp))) sep
    let free := (V \ B) \ bad
    have initial : V.card-P.card-d ≤ free.card := by
      have h := le_card_sdiff bad (V \ B)
      rw [card_sdiff_of_subset bv,card] at h
      change _ ≤ ((V \ B) \ bad).card
      omega
    apply initial.trans
    apply card_le_card_of_injOn (fun i => insert i B)
    · intro i hi
      obtain ⟨hvb,good⟩ := mem_sdiff.mp hi
      obtain ⟨hv,out⟩ := mem_sdiff.mp hvb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hv bv,by rw [card_insert_of_notMem out,card]⟩,?_⟩,subset_insert ..⟩
      intro p hp hit
      apply good
      refine mem_filter.mpr ⟨hvb,p,hp,?_⟩
      simpa only [prod_insert out,Nat.mul_comm] using hit
    · intro i hi j hj eq
      change insert i B = insert j B at eq
      have inj : i ∈ insert j B := by rw [← eq]; exact mem_insert_self .. 
      exact (mem_insert.mp inj).resolve_right (mem_sdiff.mp (mem_sdiff.mp hi).1).2
  have high (A : Finset ℕ) (hA : A ∈ E) :
      (F.bipartiteBelow (fun f e : Finset ℕ => f ⊆ e) A).card ≤ d+1 := by
    calc
      _ ≤ (A.powersetCard d).card := card_le_card (by
        intro B hB
        obtain ⟨inF,sub⟩ := mem_filter.mp hB
        exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp inF).2⟩)
      _ = _ := by rw [card_powersetCard,(mem_powersetCard.mp (mem_filter.mp hA).1).2,
        Nat.choose_succ_self_right]
  simpa only [F,card_powersetCard] using card_mul_le_card_mul (fun f e : Finset ℕ => f ⊆ e) low high

theorem binomial_misses (V P : Finset ℕ) (a : ℕ → ℕ) (b d : ℕ)
    (vs : ∀ u ∈ V, Nat.Prime u) (ps : ∀ p ∈ P, Nat.Prime p)
    (sep : ∀ p ∈ P, ∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD p] → i=j) :
    (V.card-P.card).choose (d+1) ≤ (exposed V P a b (d+1)).card := by
  apply Nat.le_of_mul_le_mul_right (c := d+1) _ (by omega)
  rw [Nat.choose_succ_right_eq]
  exact (Nat.mul_le_mul_right _ (Nat.choose_le_choose d (le_card_sdiff P V))).trans
    (face_count V P a b d vs ps sep)

/-- Choosing the translating residue at vertex primes attains the binomial
bound: precisely the subsets using none of those factors survive. -/
theorem stars (V P : Finset ℕ) (b d : ℕ) (vs : ∀ u ∈ V, Nat.Prime u)
    (ps : ∀ p ∈ P, Nat.Prime p) :
    exposed V P (fun _ => b) b d = (V \ P).powersetCard d := by
  classical
  ext A
  have aligned (p : ℕ) : b + (∏ u ∈ A, u) ≡ b [MOD p] ↔ p ∣ ∏ u ∈ A, u := by
    calc
      _ ↔ (∏ u ∈ A, u) ≡ 0 [MOD p] :=
        ⟨fun h => Nat.ModEq.add_left_cancel' b (by simpa using h),
         fun h => by simpa using h.add_left b⟩
      _ ↔ _ := Nat.modEq_zero_iff_dvd
  constructor
  · intro h
    obtain ⟨inV,miss⟩ := mem_filter.mp h
    obtain ⟨sub,size⟩ := mem_powersetCard.mp inV
    refine mem_powersetCard.mpr ⟨?_,size⟩
    intro u hu
    exact mem_sdiff.mpr ⟨sub hu,fun hp => miss u hp ((aligned u).mpr (dvd_prod_of_mem id hu))⟩
  · intro h
    obtain ⟨sub,size⟩ := mem_powersetCard.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans sdiff_subset,size⟩,?_⟩
    intro p hp hit
    obtain ⟨u,hu,dv⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (ps p hp)) id).mp
      ((aligned p).mp hit)
    have eq : p=u := (Nat.prime_dvd_prime_iff_eq (ps p hp) (vs u (mem_sdiff.mp (sub hu)).1)).mp dv
    exact (mem_sdiff.mp (sub hu)).2 (eq ▸ hp)

end ProduitsSansClasse687
#print axioms ProduitsSansClasse687.face_count
#print axioms ProduitsSansClasse687.binomial_misses
#print axioms ProduitsSansClasse687.stars
