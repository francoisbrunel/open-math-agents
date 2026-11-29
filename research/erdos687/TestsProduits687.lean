import TestsPlans687
import ProduitsDePaires687

namespace TestsProduits687
open TestsPlans687 ProduitsDePaires687

def rowHit (Q : ℕ) (s v : ℕ → ℕ) (l : ℕ × ℕ) (n : ℕ) : Prop :=
  Q*s n+v n ≡ l.2 [MOD l.1]

private theorem det_small {S : Finset ℕ} {U V p i j n : ℕ} {s v : ℕ → ℕ}
    (hs : ∀ h ∈ S, s h ≤ U) (hv : ∀ h ∈ S, v h ≤ V)
    (cut : 3*(U*V) < p) (hi : i ∈ S) (hj : j ∈ S) (hn : n ∈ S) :
    s i*v j+s j*v n+s n*v i < p := by
  have h₁ := Nat.mul_le_mul (hs i hi) (hv j hj)
  have h₂ := Nat.mul_le_mul (hs j hj) (hv n hn)
  have h₃ := Nat.mul_le_mul (hs n hn) (hv i hi)
  omega

/-- On this integer box every admissible modular row has exactly the trace
of one rational affine equation, even when it passes through at most one point. -/
theorem row_line (Q U V : ℕ) (S : Finset ℕ) (s v : ℕ → ℕ) (p a : ℕ)
    (hs : ∀ n ∈ S, s n ≤ U) (hv : ∀ n ∈ S, v n ≤ V)
    (prime : p.Prime) (pu : U<p) (pv : V<p) (cut : 3*(U*V)<p) :
    ∃ l : Line, ∀ n ∈ S, rowHit Q s v (p,a) n ↔ value l (s n) (v n)=0 := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  by_cases has : ∃ i ∈ S, rowHit Q s v (p,a) i
  case neg =>
    refine ⟨(0,0,1),?_⟩
    intro n hn
    simp [value,show ¬ rowHit Q s v (p,a) n from fun h => has ⟨n,hn,h⟩]
  obtain ⟨i,hi,hit⟩ := has
  by_cases second : ∃ j ∈ S, rowHit Q s v (p,a) j ∧ s j ≠ s i
  case neg =>
    let K := V+1
    refine ⟨(K,1,-((K*s i+v i:ℕ):ℚ)),?_⟩
    intro n hn
    have enc : value ((K:ℚ),1,-((K*s i+v i:ℕ):ℚ)) (s n) (v n)=0 ↔
        K*s n+v n = K*s i+v i := by
      simp only [value,one_mul,Nat.cast_add,Nat.cast_mul,add_neg_eq_zero]
      exact_mod_cast Iff.rfl
    rw [enc]
    constructor
    · intro other
      have se : s n = s i := by by_contra ne; exact second ⟨n,hn,other,ne⟩
      have pair := other.trans hit.symm
      change Q*s n+v n ≡ Q*s i+v i [MOD p] at pair
      rw [se] at pair
      have same := Nat.ModEq.add_left_cancel' (Q*s i) pair
      have ve : v n = v i := by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((hv n hn).trans_lt pv),Nat.mod_eq_of_lt ((hv i hi).trans_lt pv)] using same
      rw [se,ve]
    · intro eq
      have short (m) (hm : m ∈ S) : v m < K := Nat.lt_succ_of_le (hv m hm)
      have ve := congrArg (fun t => t % K) eq
      simp [Nat.add_mod,Nat.mod_eq_of_lt (short n hn),Nat.mod_eq_of_lt (short i hi)] at ve
      have se : s n = s i := by
        rw [ve] at eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos V) (Nat.add_right_cancel eq)
      simpa only [rowHit,se,ve] using hit
  obtain ⟨j,hj,hjt,ne⟩ := second
  let l : Line := ((v i:ℚ)-v j,(s j:ℚ)-s i,(s i:ℚ)*v j-(s j:ℚ)*v i)
  refine ⟨l,?_⟩
  intro n hn
  have geo : value l (s n) (v n)=0 ↔
      s i*v j+s j*v n+s n*v i=s i*v n+s j*v i+s n*v j := by
    have algebra : value l (s n) (v n) =
        ((s i*v j+s j*v n+s n*v i : ℕ):ℚ)-((s i*v n+s j*v i+s n*v j : ℕ):ℚ) := by
      simp [l,value]; ring
    rw [algebra,sub_eq_zero,Nat.cast_inj]
  rw [geo]
  have pair : 0+Q*s i+v i ≡ 0+Q*s j+v j [MOD p] := by
    simpa only [zero_add] using hit.trans hjt.symm
  constructor
  · intro other
    apply three_edges pair (by simpa only [zero_add] using hjt.trans other.symm)
      (det_small hs hv cut hi hj hn)
    have bound := det_small hs hv cut hi hn hj
    omega
  · intro col
    have distinct : ¬ s i ≡ s j [MOD p] := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((hs i hi).trans_lt pu),
        Nat.mod_eq_of_lt ((hs j hj).trans_lt pu)] using Ne.symm ne
    have same := line_recovers_row distinct pair col
    exact (by simpa only [zero_add] using same.symm : Q*s n+v n ≡ Q*s i+v i [MOD p]).trans hit

theorem modular_core (Q U V k : ℕ) (S : Finset ℕ) (s v : ℕ → ℕ)
    (hs : ∀ n ∈ S, s n ≤ U) (hv : ∀ n ∈ S, v n ≤ V) :
    ∃ T ⊆ S, T.card ≤ (k+2).choose 2 ∧ ∀ P : List (ℕ × ℕ),
      P.length ≤ k →
      (∀ z ∈ P, z.1.Prime ∧ U<z.1 ∧ V<z.1 ∧ 3*(U*V)<z.1) →
      (∀ n ∈ T, ∃ z ∈ P, rowHit Q s v z n) →
      ∀ n ∈ S, ∃ z ∈ P, rowHit Q s v z n := by
  classical
  obtain ⟨T,sub,sz,test⟩ := lines_core k S (fun n => (s n:ℚ)) (fun n => (v n:ℚ))
  refine ⟨T,sub,sz,?_⟩
  intro P size valid good
  have reps (z : ℕ × ℕ) (hz : z ∈ P) := row_line Q U V S s v z.1 z.2 hs hv
    (valid z hz).1 (valid z hz).2.1 (valid z hz).2.2.1 (valid z hz).2.2.2
  let line (z : ℕ × ℕ) : Line := if hz : z ∈ P then (reps z hz).choose else (0,0,1)
  have correct (z) (hz : z ∈ P) (n) (hn : n ∈ S) :
      rowHit Q s v z n ↔ value (line z) (s n) (v n)=0 := by
    simpa [line,hz] using (reps z hz).choose_spec n hn
  have all := test (P.map line) (by simpa using size) (by
    intro m hm
    obtain ⟨z,hz,hit⟩ := good m hm
    exact ⟨line z,List.mem_map.mpr ⟨z,hz,rfl⟩,(correct z hz m (sub hm)).mp hit⟩)
  intro n hn
  obtain ⟨l,hl,hit⟩ := all n hn
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  exact ⟨z,hz,(correct z hz n hn).mpr hit⟩

end TestsProduits687
#print axioms TestsProduits687.row_line
#print axioms TestsProduits687.modular_core
