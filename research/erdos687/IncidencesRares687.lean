import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace IncidencesRares687
open Finset

variable {L : Type*} [DecidableEq L] (hit : L → ℕ → Prop)
variable [∀ q n, Decidable (hit q n)]

def trace (S : Finset ℕ) (C : Finset L) : Finset ℕ :=
  S.filter fun n => ∀ q ∈ C, hit q n

def covers (S : Finset ℕ) (Q : Finset L) (D : Finset ℕ) : Prop :=
  ∀ n ∈ S, n ∉ D → ∃ q ∈ Q, hit q n

def capacity (k r B : ℕ) : ℕ → ℕ
  | 0 => B
  | d+1 => 1+r+k*capacity k r B d

omit [DecidableEq L] in
/-- A representative subset minimal under deletion has a witness that
misses precisely each specified site among the tested, nonexempt sites. -/
theorem private_tests (S : Finset ℕ) (k r : ℕ) :
    ∃ T ⊆ S,
      (∀ Q D, Q.card ≤ k → D.card ≤ r → covers hit T Q D → covers hit S Q D) ∧
      ∀ n ∈ T, ∃ Q D, Q.card ≤ k ∧ D.card ≤ r ∧
        (∀ q ∈ Q, ¬ hit q n) ∧ covers hit (T.erase n) Q D := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases minimal : ∀ n ∈ S, ∃ Q D, Q.card ≤ k ∧ D.card ≤ r ∧
        (∀ q ∈ Q, ¬ hit q n) ∧ covers hit (S.erase n) Q D
    · exact ⟨S,Subset.rfl,fun _ _ _ _ h => h,minimal⟩
    push Not at minimal
    obtain ⟨n,hn,red⟩ := minimal
    obtain ⟨T,sub,rep,priv⟩ := ih (S.erase n) (erase_ssubset hn)
    refine ⟨T,sub.trans (erase_subset ..),?_,priv⟩
    intro Q D qsize dsize test m hm nd
    have rest := rep Q D qsize dsize test
    by_cases eq : m = n
    · subst m
      by_contra! miss
      exact red Q D qsize dsize miss rest
    · exact rest m (mem_erase.mpr ⟨eq,hm⟩) nd

/-- Any t distinct rows meet in at most B sites. The selected labels
themselves may vary over the entire pool of candidates. -/
theorem pool_core (S : Finset ℕ) (k r t B : ℕ)
    (small : ∀ C : Finset L, C.card = t → (trace hit S C).card ≤ B) :
    ∃ T ⊆ S, T.card ≤ capacity k r B t ∧
      ∀ Q D, Q.card ≤ k → D.card ≤ r → covers hit T Q D → covers hit S Q D := by
  classical
  obtain ⟨T,sub,rep,priv⟩ := private_tests hit S k r
  have bound (d : ℕ) : ∀ C : Finset L, C.card+d=t →
      (trace hit T C).card ≤ capacity k r B d := by
    induction d with
    | zero =>
      intro C hc
      apply (card_le_card (filter_subset_filter _ sub)).trans
      exact small C (by simpa using hc)
    | succ d ih =>
      intro C hc
      let V := trace hit T C
      by_cases empty : V = ∅
      · change V.card ≤ _
        simp [empty]
      obtain ⟨n,hn⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨hnT,hnC⟩ := mem_filter.mp hn
      obtain ⟨Q,D,qsize,dsize,miss,rest⟩ := priv n hnT
      let F (q : L) := trace hit T (insert q C)
      have next (q) (hq : q ∈ Q) : (F q).card ≤ capacity k r B d := by
        have fresh : q ∉ C := fun h => miss q hq (hnC q h)
        exact ih _ (by rw [card_insert_of_notMem fresh]; omega)
      have inc : V ⊆ {n} ∪ D ∪ Q.biUnion F := by
        intro m hm
        by_cases same : m=n
        · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr same))
        by_cases except : m ∈ D
        · exact mem_union_left _ (mem_union_right _ except)
        obtain ⟨inside,all⟩ := mem_filter.mp hm
        obtain ⟨q,hq,hits⟩ := rest m (mem_erase.mpr ⟨same,inside⟩) except
        apply mem_union_right _ (mem_biUnion.mpr ⟨q,hq,?_⟩)
        exact mem_filter.mpr ⟨inside,fun j hj => (mem_insert.mp hj).elim
          (fun e => e ▸ hits) (all j)⟩
      have total : (Q.biUnion F).card ≤ k * capacity k r B d := by
        calc
          _ ≤ ∑ q ∈ Q, (F q).card := card_biUnion_le
          _ ≤ ∑ _q ∈ Q, capacity k r B d := sum_le_sum next
          _ = Q.card * capacity k r B d := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ qsize
      have b₁ := card_union_le ({n} : Finset ℕ) D
      have b₂ := card_union_le ({n} ∪ D) (Q.biUnion F)
      have b₃ := card_le_card inc
      simp only [card_singleton] at b₁
      change V.card ≤ 1+r+k*capacity k r B d
      omega
  refine ⟨T,sub,?_,rep⟩
  simpa [trace] using bound t ∅ (by simp)

/-- Normalized prime rows of modulus at least the square root of the
window length. There is no restriction on the size of the candidate pool. -/
def largeRow (H : ℕ) (l : ℕ × ℕ) (n : ℕ) : Prop :=
  l.1.Prime ∧ H ≤ l.1*l.1 ∧ l.2 < l.1 ∧ n ≡ l.2 [MOD l.1]

instance (H : ℕ) (l : ℕ × ℕ) (n : ℕ) : Decidable (largeRow H l n) := by
  unfold largeRow
  infer_instance

theorem prime_core (H k r : ℕ) (S : Finset ℕ) (inside : S ⊆ Icc 1 H) :
    ∃ T ⊆ S, T.card ≤ 1+r+k*(1+r+k) ∧ ∀ Q D,
      Q.card ≤ k → D.card ≤ r → covers (largeRow H) T Q D → covers (largeRow H) S Q D := by
  classical
  apply (by simpa [capacity] using pool_core (largeRow H) S k r 2 1 :
    (∀ C : Finset (ℕ × ℕ), C.card = 2 → (trace (largeRow H) S C).card ≤ 1) → _)
  intro C two
  obtain ⟨l,j,ne,rfl⟩ := card_eq_two.mp two
  apply card_le_one.mpr
  intro n hn m hm
  obtain ⟨ns,nall⟩ := mem_filter.mp hn
  obtain ⟨ms,mall⟩ := mem_filter.mp hm
  obtain ⟨lp,lbig,lc,ln⟩ := nall l (by simp)
  obtain ⟨jp,jbig,jc,jn⟩ := nall j (by simp)
  have lm := (mall l (by simp)).2.2.2
  have jm := (mall j (by simp)).2.2.2
  have pd : l.1 ≠ j.1 := by
    intro eq
    apply ne
    apply Prod.ext eq
    change n % l.1 = l.2 % l.1 at ln
    change n % j.1 = j.2 % j.1 at jn
    rw [Nat.mod_eq_of_lt lc] at ln
    rw [Nat.mod_eq_of_lt jc] at jn
    simpa only [eq] using ln.symm.trans (by simpa only [eq] using jn)
  have big : H ≤ l.1*j.1 := by
    rcases le_total l.1 j.1 with le | ge
    · exact lbig.trans (Nat.mul_le_mul_left _ le)
    · exact jbig.trans (Nat.mul_le_mul_right _ ge)
  have nr := ln.trans lm.symm
  have jr := jn.trans jm.symm
  have cop := (Nat.coprime_primes lp jp).mpr pd
  have nsI := mem_Icc.mp (inside ns)
  have msI := mem_Icc.mp (inside ms)
  rcases lt_trichotomy n m with lt | eq | gt
  · have dv := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' lt.le).mp nr)
      ((Nat.modEq_iff_dvd' lt.le).mp jr)
    have := Nat.le_of_dvd (by omega : 0 < m-n) dv
    omega
  · exact eq
  · have dv := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' gt.le).mp nr.symm)
      ((Nat.modEq_iff_dvd' gt.le).mp jr.symm)
    have := Nat.le_of_dvd (by omega : 0 < n-m) dv
    omega

end IncidencesRares687
#print axioms IncidencesRares687.private_tests
#print axioms IncidencesRares687.pool_core
#print axioms IncidencesRares687.prime_core
