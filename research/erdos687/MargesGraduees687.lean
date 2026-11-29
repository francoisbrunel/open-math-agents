import LoiSansTrou687

namespace MargesGraduees687
open Finset MargesPaires687

/-- Only one large prime can occur in a tested divisor. Its prescribed
first marginals can therefore be coupled to cover the entire empty atom. -/
theorem first_only (P : Finset ℕ) (u : ℕ → ℚ)
    (lo : ∀ p ∈ P, 0≤u p) (hi : ∀ p ∈ P, u p<1)
    (enough : 1≤∑ p ∈ P, u p) :
    ∃ m : Finset ℕ → ℚ, (∀ A ⊆ P, 0≤m A) ∧ m ∅=0 ∧ moment P ∅ m=1 ∧
      (∀ p ∈ P, moment P {p} m=u p) ∧
      ∀ V ⊆ P, 2≤V.card → moment P V m ≤ ∏ p ∈ V, u p := by
  let high := singletonMass P u
  let low := dropEmpty (independent P u)
  have base : moment P ∅ (independent P u)=1 := by
    rw [product_moment _ _ _ (empty_subset _)]
    simp
  have live : 0 < independent P u ∅ := by
    simp only [independent,prod_empty,sdiff_empty,one_mul]
    exact prod_pos fun p hp => sub_pos.mpr (hi p hp)
  have lower : moment P ∅ low<1 := by
    change moment P ∅ (dropEmpty (independent P u))<1
    rw [drop_total,base]
    linarith
  have upper : 1≤moment P ∅ high := by simpa [high,singleton_moment] using enough
  obtain ⟨t,ht,hu,hunit⟩ := mix_to_unit _ _ lower upper
  refine ⟨fun A => t*high A+(1-t)*low A,?_,?_,(mix_moment _ _ _ _ _).trans hunit,?_,?_⟩
  · intro A hA
    have h : 0≤high A := sum_nonneg fun p hp => by split_ifs <;> first | exact lo p hp | rfl
    have l : 0≤low A := by
      dsimp only [low,dropEmpty]
      split_ifs
      · exact le_rfl
      · exact LoiSansTrou687.product_nonneg P A u hA lo (fun p hp => (hi p hp).le)
    positivity
  · simp [high,low,singletonMass,dropEmpty]
  · intro p hp
    have h : moment P {p} high = u p := by simp [high,singleton_moment,hp]
    have l : moment P {p} low = u p := by
      rw [show low=dropEmpty (independent P u) from rfl,drop_nonempty _ _ (singleton_nonempty _),
        product_moment _ _ _ (singleton_subset_iff.mpr hp)]
      simp
    rw [mix_moment,h,l]
    ring
  · intro V sub size
    have many (p : ℕ) : ¬V⊆{p} := by
      intro h
      have c := card_le_card h
      simp at c
      omega
    have h : moment P V high=0 := by simp [high,singleton_moment,many]
    have l : moment P V low=∏ p ∈ V, u p := by
      rw [show low=dropEmpty (independent P u) from rfl,drop_nonempty _ _ (card_pos.mp (by omega)),
        product_moment _ _ _ sub]
    rw [mix_moment,h,l,mul_zero,zero_add]
    exact mul_le_of_le_one_left (prod_nonneg fun p hp => lo p (sub hp)) (by linarith)

def tableMoment (S L T V : Finset ℕ) (m : Finset ℕ → Finset ℕ → ℚ) :=
  ∑ A ∈ S.powerset.filter (fun A => T⊆A), moment L V (m A)

/-- The small-prime law m and the auxiliary laws nu(p) can be different.
Only the tested small moments of nu(p) matter for a mixed divisor. -/
theorem lift (S L : Finset ℕ) (m : Finset ℕ → ℚ) (nu : ℕ → Finset ℕ → ℚ)
    (u : ℕ → ℚ) (pos : ∀ A ⊆ S, 0<m A)
    (lo : ∀ A ⊆ S, ∀ p ∈ L, 0≤u p*nu p A)
    (hi : ∀ A ⊆ S, ∀ p ∈ L, u p*nu p A<m A)
    (enough : m ∅ ≤ ∑ p ∈ L, u p*nu p ∅) :
    ∃ table : Finset ℕ → Finset ℕ → ℚ,
      (∀ A ⊆ S, ∀ B ⊆ L, 0≤table A B) ∧ table ∅ ∅=0 ∧
      (∀ T, tableMoment S L T ∅ table=moment S T m) ∧
      (∀ p ∈ L, ∀ T, tableMoment S L T {p} table=u p*moment S T (nu p)) ∧
      ∀ A ⊆ S, ∀ V ⊆ L, 2≤V.card → moment L V (table A) ≤
        m A * ∏ p ∈ V, (u p*nu p A/m A) := by
  classical
  let r (A : Finset ℕ) (p : ℕ) := u p*nu p A/m A
  have small (A : Finset ℕ) (sub : A⊆S) (p : ℕ) (hp : p∈L) : r A p < 1 :=
    (div_lt_one (pos A sub)).mpr (hi A sub p hp)
  have non (A : Finset ℕ) (sub : A⊆S) (p : ℕ) (hp : p∈L) : 0 ≤ r A p :=
    div_nonneg (lo A sub p hp) (pos A sub).le
  have budget : 1 ≤ ∑ p ∈ L, r ∅ p := by
    simp only [r,←sum_div]
    exact (one_le_div (pos ∅ (empty_subset _))).mpr enough
  obtain ⟨special,sp,s0,s1,ss,sCap⟩ := first_only L (r ∅) (non ∅ (empty_subset _))
    (small ∅ (empty_subset _)) budget
  let law (A : Finset ℕ) := if A=∅ then special else independent L (r A)
  have mass (A : Finset ℕ) : moment L ∅ (law A)=1 := by
    by_cases h : A=∅
    · simpa [law,h] using s1
    · simp [law,h,product_moment]
  have one (A : Finset ℕ) (p : ℕ) (hp : p∈L) : moment L {p} (law A)=r A p := by
    by_cases h : A=∅
    · simpa [law,h] using ss p hp
    · simp [law,h,product_moment _ _ _ (singleton_subset_iff.mpr hp)]
  have scale (A V : Finset ℕ) :
      moment L V (fun B => m A*law A B)=m A*moment L V (law A) := by simp [moment,mul_sum]
  refine ⟨fun A B => m A*law A B,?_,by simp [law,s0],?_,?_,?_⟩
  · intro A sub B hB
    apply mul_nonneg (pos A sub).le
    by_cases h : A=∅
    · simpa [law,h] using sp B hB
    · simpa [law,h] using LoiSansTrou687.product_nonneg L B (r A) hB (non A sub)
        (fun p hp => (small A sub p hp).le)
  · intro T
    unfold tableMoment
    apply sum_congr rfl
    intro A _
    exact (scale A ∅).trans (by rw [mass,mul_one])
  · intro p hp T
    unfold tableMoment
    rw [show u p * moment S T (nu p) =
        ∑ A ∈ S.powerset.filter (fun A => T⊆A), u p*nu p A by simp [moment,mul_sum]]
    apply sum_congr rfl
    intro A hA
    have nz := (pos A (mem_powerset.mp (mem_filter.mp hA).1)).ne'
    rw [scale,one _ _ hp]
    unfold r
    field_simp
  · intro A hA V hV size
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ (pos A hA).le
    by_cases h : A=∅
    · simpa [law,h,r] using sCap V hV size
    · exact (show moment L V (law A)=∏ p ∈ V, r A p by
        simp [law,h,product_moment _ _ _ hV]).le

end MargesGraduees687
#print axioms MargesGraduees687.first_only
#print axioms MargesGraduees687.lift
