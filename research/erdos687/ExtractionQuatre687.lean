import GrilleDense687
import DiagonalesPropres687

namespace ExtractionQuatre687
open Finset

/-- Four actual marked sites in one translated arithmetic grid. Their
two diagonals are separated at every prescribed foreign modulus. -/
theorem extract (S T I J P : Finset ℕ) (p q M : ℕ)
    (rangeT : ∀ n∈S, ∀ i∈I, ∀ j∈J,n+(i*p+j*q)∈T)
    (unit : ∀ s∈P,s.Coprime q) (short : ∀ s∈P,∀ j∈J,j<s)
    (mass : M*T.card<S.card*I.card*J.card)
    (rich : J.card*(I.card*J.card+I.offDiag.card*(2*P.card+1))<M^2) :
    ∃ t∈T, ∃ e∈I.offDiag, ∃ a∈J, ∃ b∈J, a≠b ∧
      (∀ i∈({e.1,e.2}:Finset ℕ),∀ j∈({a,b}:Finset ℕ),
          ∃ n∈S,n+(i*p+j*q)=t) ∧
      ∀ s∈P,(e.1*p+b*q)%s≠(e.2*p+a*q)%s ∧ (e.2*p+b*q)%s≠(e.1*p+a*q)%s := by
  classical
  obtain ⟨t,ht,many⟩ := GrilleDense687.translate S T I J (fun i j => i*p+j*q) rangeT M mass
  let col (j : ℕ) := I.filter fun i => t∈S.image (fun n => n+(i*p+j*q))
  have upper : (∑ j∈J,(col j).card)≤I.card*J.card := calc
    _ ≤ ∑ _j∈J,I.card := sum_le_sum fun _ _ => card_filter_le _ _
    _ = _ := by simp [mul_comm]
  have square : M^2≤(∑ j∈J,(col j).card)^2 := Nat.pow_le_pow_left many.le 2
  have dense := lt_of_le_of_lt (Nat.mul_le_mul_left J.card
    (Nat.add_le_add_right upper (I.offDiag.card*(2*P.card+1)))) (rich.trans_le square)
  obtain ⟨e,he,wide⟩ := GrilleDense687.common_columns I J col (fun _ _ => filter_subset _ _) _ dense
  let C := GrilleDense687.common J col e.1 e.2
  have inc {j : ℕ} (hj : j∈C) : j∈J := (mem_filter.mp hj).1
  obtain ⟨a,ha,b,hb,ne,diag⟩ := DiagonalesPropres687.pick C P
    (fun s j => (e.1*p+j*q)%s) (fun s j => (e.2*p+j*q)%s)
    (fun s hs => DiagonalesPropres687.affine_injective _ (unit _ hs) (fun _ h => short _ hs _ (inc h)))
    (fun s hs => DiagonalesPropres687.affine_injective _ (unit _ hs) (fun _ h => short _ hs _ (inc h))) wide
  refine ⟨t,ht,e,he,a,inc ha,b,inc hb,ne,?_,diag⟩
  intro i hi j hj
  have jc : j∈C := by
    rcases (show j=a ∨ j=b by simpa using hj) with rfl|rfl
    · exact ha
    · exact hb
  obtain ⟨_,left,right⟩ := mem_filter.mp jc
  rcases (show i=e.1 ∨ i=e.2 by simpa using hi) with rfl|rfl
  · exact mem_image.mp (mem_filter.mp left).2
  · exact mem_image.mp (mem_filter.mp right).2

end ExtractionQuatre687
#print axioms ExtractionQuatre687.extract
