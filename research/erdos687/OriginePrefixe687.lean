import InverseNatif687

namespace OriginePrefixe687

def Anchored (x z T J : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, (∀ p ≤ z, a p = 0) ∧
    ∀ n ∈ Finset.Icc (T+1) (T+J), ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]

/-- Allowing all phases of a fixed zero prefix recovers the official
coverage question exactly. One early primorial of origins suffices. -/
theorem phases {x z J : ℕ} : Green46.IsCoveredByResidues x J ↔
    ∃ T < primorial z, Anchored x z T J := by
  constructor
  · rintro ⟨b,hb⟩
    let P := (Finset.range (z+1)).filter Nat.Prime
    let r (p : ℕ) := p - b p%p
    have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
    have cop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p hp q hq ne => (Nat.coprime_primes (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2).mpr ne
    let T := Nat.chineseRemainderOfFinset r id P nz cop
    have small : (T : ℕ) < primorial z := Nat.chineseRemainderOfFinset_lt_prod _ _ nz cop
    refine ⟨T,small,fun p => if p ≤ z then 0 else (T:ℕ)+b p,
      fun p hp => by simp [hp],?_⟩
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,hx,prime,hit⟩ := hb (n-(T:ℕ)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have equiv : (T:ℕ)+(n-(T:ℕ)) = n := by omega
    by_cases hp : p ≤ z
    · have member : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime⟩
      have coord : (T:ℕ) ≡ r p [MOD p] := T.2 p member
      have hit' : n-(T:ℕ) ≡ b p%p [MOD p] := hit.trans (by simp [Nat.ModEq])
      have cancel : r p + b p%p = p := by
        dsimp [r]
        have := Nat.mod_lt (b p) prime.pos
        omega
      refine ⟨p,hx,prime,?_⟩
      simpa [equiv,cancel,hp,Nat.ModEq] using coord.add hit'
    · exact ⟨p,hx,prime,by simpa only [equiv,if_neg hp] using hit.add_left (T:ℕ)⟩
  · rintro ⟨T,_,a,_,ha⟩
    let b (p : ℕ) := a p+p-(T%p)
    refine ⟨b,?_⟩
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,hp,prime,hit⟩ := ha (T+n) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have lift : T ≡ T%p [MOD p] := by simp [Nat.ModEq]
    have good : T+b p ≡ a p [MOD p] := calc
      _ ≡ T%p+b p [MOD p] := lift.add_right _
      _ = a p+p := by have := Nat.mod_lt T prime.pos; dsimp [b]; omega
      _ ≡ a p [MOD p] := by simp [Nat.ModEq]
    exact ⟨p,hp,prime,(hit.trans good.symm).add_left_cancel' T⟩

end OriginePrefixe687

#print axioms OriginePrefixe687.phases
