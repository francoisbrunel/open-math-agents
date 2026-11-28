import Mathlib.Tactic

namespace DirectionsBlocs687

/-- Two displacements of hits of the same residue, even in different
windows, have determinant divisible by its modulus. -/
theorem determinant {p M u v a b : ℤ} (h : p ∣ M*u+v) (g : p ∣ M*a+b) :
    p ∣ u*b-a*v := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  refine ⟨u*t-a*s,?_⟩
  linear_combination u*ht-a*hs

/-- On a grid of K rows and W consecutive columns a modulus above
2KW admits only parallel short displacements in the entire grid. -/
theorem parallel {p M K W u v a b : ℤ} (h : p ∣ M*u+v) (g : p ∣ M*a+b)
    (hu : |u| ≤ K) (ha : |a| ≤ K) (hv : |v| ≤ W) (hb : |b| ≤ W)
    (size : 2*K*W < p) : u*b=a*v := by
  have limit : |u*b-a*v| ≤ 2*K*W := calc
    _ ≤ |u*b| + |a*v| := abs_sub _ _
    _ = |u| * |b| + |a| * |v| := by rw [abs_mul,abs_mul]
    _ ≤ K*W+K*W := add_le_add
      (mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu))
      (mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))
    _ = _ := by ring
  obtain ⟨t,eqn⟩ := determinant h g
  by_cases zero : t=0
  · simp [zero] at eqn
    linarith
  · have tp : (1:ℤ) ≤ |t| := by have := abs_pos.mpr zero; omega
    have pp : 0 ≤ p := by linarith [abs_nonneg (u*b-a*v)]
    have big := mul_le_mul_of_nonneg_left tp pp
    rw [eqn,abs_mul,abs_of_nonneg pp] at limit
    linarith

/-- Sharing a primitive direction with positive integer displacement n
between two distinct primes forces their product to divide n. -/
theorem unique_modulus {p q n H : ℕ} (cop : p.Coprime q) (size : H < p*q)
    (pos : 0<n) (inside : n≤H) (hp : p ∣ n) (hq : q ∣ n) : False :=
  size.not_ge ((Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd hp hq)).trans inside)

/-- Zero determinant with a primitive vector gives an integral, rather
than merely rational, step along that direction. -/
theorem primitive_steps {u v a b : ℤ} (primitive : IsCoprime u v) (det : u*b=a*v) :
    ∃ k : ℤ, a=k*u ∧ b=k*v := by
  obtain ⟨s,t,bez⟩ := primitive
  refine ⟨s*a+t*b,?_,?_⟩
  · linear_combination -a*bez-t*det
  · linear_combination -b*bez+s*det

/-- Positively oriented primitive candidates yielding the same sampled
period are identical, which is needed in the lower tail count. -/
theorem primitive_unique {u v a b : ℤ} (ua : 0<u) (aa : 0<a)
    (left : IsCoprime u v) (right : IsCoprime a b) (det : u*b=a*v) :
    u=a ∧ v=b := by
  obtain ⟨k,ak,bk⟩ := primitive_steps left det
  obtain ⟨s,t,bez⟩ := right
  rw [ak,bk] at bez
  have one : k*(s*u+t*v)=1 := by linear_combination bez
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp one with good | bad
  · simp_all
  · rw [bad.1] at ak
    linarith

/-- A repeated prime residue on two grid cells supplies exactly the
short lattice displacement used in the determinant argument. -/
theorem displacement {p M j k r s : ℤ} (h : M*j+r ≡ M*k+s [ZMOD p]) :
    p ∣ M*(k-j)+(s-r) := by
  have d := Int.modEq_iff_dvd.mp h
  convert d using 1 <;> ring

/-- The dyadic prime-interval argument in finite form. For a fixed
cofactor d only C*d centers are available, and the interval sieve
contributes a cap proportional to 1/d at each center. -/
theorem interval_count (P : Finset ℕ) (D C B : ℕ) (interval : ℕ → ℕ → Finset ℕ)
    (locate : ∀ p ∈ P, ∃ d ∈ Finset.Icc 1 D, ∃ u ∈ Finset.range (C*d), p ∈ interval d u)
    (cap : ∀ d ∈ Finset.Icc 1 D, ∀ u ∈ Finset.range (C*d),
      (interval d u).card ≤ B/d) : P.card ≤ D*(C*B) := by
  classical
  let rows (d : ℕ) := (Finset.range (C*d)).biUnion (interval d)
  have inside : P ⊆ (Finset.Icc 1 D).biUnion rows := by
    intro p hp
    obtain ⟨d,hd,u,hu,h⟩ := locate p hp
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_biUnion.mpr ⟨u,hu,h⟩⟩
  have cost (d : ℕ) (hd : d ∈ Finset.Icc 1 D) : (rows d).card ≤ C*B := calc
    _ ≤ ∑ u ∈ Finset.range (C*d), (interval d u).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range (C*d), B/d := Finset.sum_le_sum (cap d hd)
    _ = C*(d*(B/d)) := by simp [Nat.mul_assoc]
    _ ≤ C*B := Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using Nat.div_mul_le_self B d)
  calc
    _ ≤ _ := Finset.card_le_card inside
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (rows d).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc 1 D, C*B := Finset.sum_le_sum cost
    _ = _ := by simp

/-- Distinct period multipliers below p cannot realize the same
nonzero displacement at that prime. The target is the residue of -v. -/
theorem unique_period {p m u h k r : ℕ} (unit : p.Coprime (m*u))
    (hp : h<p) (kp : k<p) (a : (m*u)*h ≡ r [MOD p])
    (b : (m*u)*k ≡ r [MOD p]) : h=k := by
  have eqn := Nat.ModEq.cancel_left_of_coprime unit (a.trans b.symm)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt kp] using eqn

/-- The inverse-square counting argument uses one admissible period
per ordered candidate displacement, independently of the covering rows. -/
theorem period_count (T U V : Finset ℕ) (realizes : ℕ → ℕ → ℕ → Prop)
    (located : ∀ h ∈ T, ∃ u ∈ U, ∃ v ∈ V, realizes h u v)
    (unique : ∀ h ∈ T, ∀ k ∈ T, ∀ u ∈ U, ∀ v ∈ V,
      realizes h u v → realizes k u v → h=k) : T.card ≤ U.card*V.card := by
  classical
  let f (h : ↥T) : ℕ × ℕ := ((located h h.property).choose,
    (located h h.property).choose_spec.2.choose)
  have mem (h : ↥T) : (f h).1 ∈ U ∧ (f h).2 ∈ V ∧ realizes h (f h).1 (f h).2 :=
    ⟨(located h h.property).choose_spec.1,(located h h.property).choose_spec.2.choose_spec⟩
  have inj : Function.Injective f := by
    intro h k e
    have hk := (mem k).2.2
    rw [← e] at hk
    exact Subtype.ext (unique h h.property k k.property _ (mem h).1 _ (mem h).2.1 (mem h).2.2 hk)
  let g (h : ↥T) : ↥(U ×ˢ V) := ⟨f h,Finset.mem_product.mpr ⟨(mem h).1,(mem h).2.1⟩⟩
  have bound := Fintype.card_le_of_injective g (fun a b e => inj (congrArg Subtype.val e))
  simpa using bound

end DirectionsBlocs687
#print axioms DirectionsBlocs687.displacement
#print axioms DirectionsBlocs687.determinant
#print axioms DirectionsBlocs687.parallel
#print axioms DirectionsBlocs687.primitive_steps
#print axioms DirectionsBlocs687.primitive_unique
#print axioms DirectionsBlocs687.unique_modulus
#print axioms DirectionsBlocs687.interval_count
#print axioms DirectionsBlocs687.unique_period
#print axioms DirectionsBlocs687.period_count
