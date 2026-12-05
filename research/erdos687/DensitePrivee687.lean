import TransfertAdmissible687
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card

namespace DensitePrivee687
open Finset TransfertAdmissible687

/-- In a cover, every site contributes at least two to the sum of its
number of hits and the indicator that it has a unique hit. -/
theorem private_incidence (S : Finset ℕ) (hits : ℕ → ℕ)
    (covered : ∀ n ∈ S, 0 < hits n) :
    2*S.card ≤ (∑ n ∈ S, hits n) + (S.filter fun n => hits n = 1).card := by
  have h : ∑ n ∈ S, 2 ≤ ∑ n ∈ S, (hits n + if hits n = 1 then 1 else 0) := by
    apply sum_le_sum
    intro n hn
    have := covered n hn
    split <;> omega
  simpa [sum_add_distrib, Finset.sum_ite, Nat.mul_comm] using h

/-- Double counting the incidences gives a budget for an actual family
of chosen rows, with a separate cap for uniquely covered sites. -/
theorem row_budget (S P : Finset ℕ) (a : ℕ → ℕ) (U V : ℕ → ℕ)
    (cover : ∀ n ∈ S, ∃ p ∈ P, n % p = a p)
    (raw : ∀ p ∈ P, (S.filter fun n => n % p = a p).card ≤ U p)
    (priv : ∀ p ∈ P, (S.filter fun n => n % p = a p ∧
      (P.filter fun r => n % r = a r).card = 1).card ≤ V p) :
    2*S.card ≤ (∑ p ∈ P, U p) + ∑ p ∈ P, V p := by
  classical
  let d := fun n => (P.filter fun p => n % p = a p).card
  have pos : ∀ n ∈ S, 0 < d n := by
    intro n hn
    obtain ⟨p,hp,he⟩ := cover n hn
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  have count (keep : ℕ → Prop) [DecidablePred keep] :
      (∑ n ∈ S, if keep n then d n else 0) =
      ∑ p ∈ P, (S.filter fun n => n % p = a p ∧ keep n).card := by
    calc
      _ = ∑ n ∈ S, ∑ p ∈ P, (if n % p = a p ∧ keep n then 1 else 0) := by
        apply sum_congr rfl
        intro n hn
        by_cases k : keep n <;> simp [k,d]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        simp
  have tally : ∑ n ∈ S, d n ≤ ∑ p ∈ P, U p := by
    have h := count (fun _ => True)
    simp only [ite_true,and_true] at h
    exact h.trans_le (sum_le_sum raw)
  have unique : (S.filter fun n => d n = 1).card ≤ ∑ p ∈ P, V p := by
    have h := count (fun n => d n = 1)
    have eq : (S.filter fun n => d n = 1).card =
        ∑ n ∈ S, if d n = 1 then d n else 0 := by
      have replace (n : ℕ) : (if d n = 1 then d n else 0) =
          (if d n = 1 then 1 else 0) := by split <;> simp_all
      simp [replace]
    exact eq.trans_le (h.trans_le (sum_le_sum priv))
  exact (private_incidence S d pos).trans (Nat.add_le_add tally unique)

/-- Any earlier prime induces exactly one excluded quotient residue.
The equivalence allows a lower sieve as well as an upper sieve on a row. -/
theorem affine_residue {p q offset residue : ℕ}
    (pp : p.Prime) (qp : q.Prime) (diff : q ≠ p) :
    ∃ c < q, ∀ j, (offset+p*j) % q = residue % q ↔ j % q = c := by
  let f : Fin q → Fin q := fun c =>
    ⟨(offset+p*c.val) % q, Nat.mod_lt _ qp.pos⟩
  have inj : Function.Injective f := by
    intro c d h
    have eq : offset+p*c.val ≡ offset+p*d.val [MOD q] := congrArg Fin.val h
    have hm := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes qp pp).mpr diff)
      (Nat.ModEq.add_left_cancel' offset eq)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt c.isLt,Nat.mod_eq_of_lt d.isLt] using hm
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective inj ⟨residue%q,Nat.mod_lt _ qp.pos⟩
  have hit : offset+p*c.val ≡ residue [MOD q] := congrArg Fin.val hc
  refine ⟨c.val,c.isLt,fun j => ⟨?_,?_⟩⟩
  · intro he
    have eq : offset+p*j ≡ offset+p*c.val [MOD q] := he.trans hit.symm
    have hm := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes qp pp).mpr diff)
      (Nat.ModEq.add_left_cancel' offset eq)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt c.isLt] using hm
  · intro he
    have eq : j ≡ c.val [MOD q] := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt c.isLt] using he
    exact ((eq.mul_left p).add_left offset).trans hit

theorem omitted_on_quotient (S : Finset ℕ) {p q offset residue : ℕ}
    (pp : p.Prime) (qp : q.Prime) (diff : q ≠ p)
    (avoid : ∀ j ∈ S, (offset+p*j) % q ≠ residue % q) : misses S q := by
  obtain ⟨c,hc,h⟩ := affine_residue (offset := offset) (residue := residue) pp qp diff
  exact ⟨c,hc,fun j hj he => avoid j hj ((h j).mpr he)⟩

/-- Track the remaining interval sites together with the counts of
first removals in the specified order. -/
def sieveRows (a : ℕ → ℕ) (S : Finset ℕ) : List ℕ → Finset ℕ × List ℕ
  | [] => (S,[])
  | p :: ps =>
    let hit := S.filter fun n => n % p = a p % p
    let later := sieveRows a (S \ hit) ps
    (later.1,hit.card :: later.2)

theorem buchstab_partition (a : ℕ → ℕ) (S : Finset ℕ) (ps : List ℕ) :
    (sieveRows a S ps).1.card + (sieveRows a S ps).2.sum = S.card := by
  induction ps generalizing S with
  | nil => simp [sieveRows]
  | cons p ps ih =>
    let hit := S.filter fun n => n % p = a p % p
    have ht := ih (S \ hit)
    have hcard : (S \ hit).card + hit.card = S.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    change (sieveRows a (S \ hit) ps).1.card +
      (hit.card :: (sieveRows a (S \ hit) ps).2).sum = S.card
    rw [List.sum_cons]
    omega

/-- A private quotient set omits a class for every prime through x
except possibly its own prime p. The only other costs are primes above x. -/
theorem private_cap (S : Finset ℕ) (M x p R : ℕ) (hp : p.Prime)
    (inside : S ⊆ range M)
    (other : ∀ q, q.Prime → q ≤ x → q ≠ p → misses S q)
    (cap : ∀ T ⊆ range M, (∀ q, q.Prime → misses T q) → T.card ≤ R) :
    let tail := ((range (M+1)).filter (fun q => q.Prime ∧ x < q ∧ q ≠ p)).toList
    (S.card:ℚ) * (1-1/(p:ℚ)) * (tail.map (fun q : ℕ => 1-1/(q:ℚ))).prod ≤ R := by
  classical
  dsimp only
  let Q := (range (M+1)).filter (fun q => q.Prime ∧ x < q ∧ q ≠ p)
  let qs := p :: Q.toList
  have pos : ∀ q ∈ qs, 0 < q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.pos
    · exact (mem_filter.mp (mem_toList.mp hq)).2.1.pos
  obtain ⟨T,ht,hm,hw⟩ := thin qs S pos
  have adm : ∀ q, q.Prime → misses T q := by
    intro q prime
    by_cases eq : q = p
    · subst q
      exact hm p (List.mem_cons_self ..)
    by_cases small : q ≤ x
    · obtain ⟨c,hc,h⟩ := other q prime small eq
      exact ⟨c,hc,fun n hn => h n (ht hn)⟩
    by_cases inM : q ≤ M
    · exact hm q (List.mem_cons_of_mem _ (mem_toList.mpr (mem_filter.mpr
        ⟨mem_range.mpr (by omega),prime,by omega,eq⟩)))
    · refine ⟨M,by omega,?_⟩
      intro n hn
      have h := mem_range.mp (inside (ht hn))
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have bound : (T.card:ℚ) ≤ R := by exact_mod_cast cap T (ht.trans inside) adm
  simpa only [qs, Q, List.map_cons,List.prod_cons,mul_assoc] using hw.trans bound

/-- A lower bound for the integrated saving on one band, obtained
from the midpoint of the convex reciprocal and the right endpoint weight. -/
def slab (l r D : ℚ) : ℚ := (r-l)/r*(2/(499/250-(l+r)/2)-D)

def four (l r D : ℚ) : ℚ :=
  let h := (r-l)/4
  slab l (l+h) D + slab (l+h) (l+2*h) D +
  slab (l+2*h) (l+3*h) D + slab (l+3*h) r D

theorem margins :
    let excess : ℚ := 4/(499/250)/249
    excess < four (361/400) (249/250) (1827/1000) ∧
    excess < four (4/5) (224/250) (1669/1000) ∧
    excess < four (87/125) (199/250) (1538/1000) ∧
    excess < four (149/250) (174/250) (1427/1000) ∧
    excess < four (499/1000) (149/250) (1333/1000) ∧
    excess < four (499/1000) (273/500) (1265/1000) := by
  norm_num [four,slab]

theorem beyond_three_halves :
    let a : ℚ := 471/1000
    let v : ℚ := 12/25
    let d : ℚ := 113/100
    d < 2/(2-a) ∧
      2*(2-4*a)^3/(6*a^3*(2-a)) < (v-a)/v*(2/(2-(a+v)/2)-d) := by
  norm_num

theorem perturbation_margin :
    3 * (∑ j ∈ range 8, (5/4:ℚ)^(2*j)) / 100000 < 20358/10000000 := by
  norm_num [Finset.sum_range_succ]

end DensitePrivee687
#print axioms DensitePrivee687.private_incidence
#print axioms DensitePrivee687.row_budget
#print axioms DensitePrivee687.affine_residue
#print axioms DensitePrivee687.omitted_on_quotient
#print axioms DensitePrivee687.buchstab_partition
#print axioms DensitePrivee687.private_cap
#print axioms DensitePrivee687.margins
#print axioms DensitePrivee687.beyond_three_halves
#print axioms DensitePrivee687.perturbation_margin
