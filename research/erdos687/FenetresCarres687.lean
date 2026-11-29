import HauteurCarres687

namespace FenetresCarres687
open Finset HauteurCarres687

/-- All four sites of component i must lie in the prescribed window W i. -/
structure Located (x g H : ℕ) (W : Fin g → Finset ℕ) extends Frame x g H where
  inside : ∀ m : Vertex g, point m ∈ W m.1

theorem four {x g H : ℕ} {W : Fin g → Finset ℕ} (F : Located x g H W)
    (sep : ∀ i j, i≠j → Disjoint (W i) (W j)) (i : Fin g) :
    ((Transfert687.survivors F.z H F.early) ∩ W i).card=4 := by
  classical
  let f (b : Bool × Bool) := F.point (i,b)
  have inj : Function.Injective f := by
    intro b c h
    exact congrArg Prod.snd (F.separatePoints h)
  have eqn : Transfert687.survivors F.z H F.early ∩ W i = univ.image f := by
    rw [← F.stock]
    ext n
    constructor
    · intro hn
      obtain ⟨h,w⟩ := mem_inter.mp hn
      obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
      have eqj : j=i := by
        by_contra diff
        exact Finset.disjoint_left.mp (sep j i diff) (F.inside (j,b)) w
      subst j
      exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
    · intro hn
      obtain ⟨b,_,rfl⟩ := mem_image.mp hn
      exact mem_inter.mpr ⟨mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩,F.inside (i,b)⟩
  rw [eqn,card_image_of_injective _ inj]
  decide

noncomputable def height (x g : ℕ) (W : ℕ → Fin g → Finset ℕ) :=
  sSup {H : ℕ | Nonempty (Located x g H (W H))}

theorem upper {x g y : ℕ} (W : ℕ → Fin g → Finset ℕ)
    (xy : x≤y) (reserve : g≤(y.primesLE\x.primesLE).card) :
    height x g W≤Erdos687.Y y := by
  classical
  let A : Set ℕ := {H | Nonempty (Located x g H (W H))}
  change sSup A≤_
  by_cases hn : A.Nonempty
  · exact csSup_le hn (fun _ ⟨F⟩ => finish F.toFrame xy reserve)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp

end FenetresCarres687
#print axioms FenetresCarres687.four
#print axioms FenetresCarres687.upper
