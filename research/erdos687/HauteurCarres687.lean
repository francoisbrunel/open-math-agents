import InverseNatif687

namespace HauteurCarres687
open Finset

abbrev Vertex (g : ℕ) := Fin g × Bool × Bool

def side {g : ℕ} (axis : Bool) (m : Vertex g) := if axis then m.2.1 else m.2.2

/-- The entire early survivor stock consists of disjoint four-point
rectangles and the final primes have precisely the indicated incidences.
Singleton residue classes outside their designated rectangle are allowed. -/
structure Frame (x g H : ℕ) where
  z : ℕ
  zx : z≤x
  early : ℕ → ℕ
  label : Fin g × Bool → ℕ
  point : Vertex g → ℕ
  separateLabels : Function.Injective label
  separatePoints : Function.Injective point
  band : univ.image label=x.primesLE\z.primesLE
  stock : univ.image point=Transfert687.survivors z H early
  incidence : ∀ k m n, point m % label k=point n % label k ↔
    m=n ∨ (m.1=k.1 ∧ n.1=k.1 ∧ side k.2 m=side k.2 n)

theorem finish {x g H y : ℕ} (F : Frame x g H) (xy : x≤y)
    (reserve : g≤(y.primesLE\x.primesLE).card) : H≤Erdos687.Y y := by
  classical
  let origin (i : Fin g) := F.point (i,false,false)
  let late (p : ℕ) := if h : ∃ k,F.label k=p then origin (Classical.choose h).1 else 0
  have selected (k : Fin g × Bool) : late (F.label k)=origin k.1 := by
    have ex : ∃ j,F.label j=F.label k := ⟨k,rfl⟩
    have same := F.separateLabels (Classical.choose_spec ex)
    simp only [late,dif_pos ex,same]
  let a (p : ℕ) := if p≤F.z then F.early p else late p
  let left := (univ : Finset (Fin g)).image fun i => F.point (i,true,true)
  have inclusion : Transfert687.survivors x H a⊆left := by
    intro n hn
    obtain ⟨inI,skip⟩ := mem_filter.mp hn
    have earlier : n∈Transfert687.survivors F.z H F.early := by
      refine mem_filter.mpr ⟨inI,fun p hp => ?_⟩
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
      simpa [a,le] using skip p (Nat.mem_primesLE.mpr ⟨le.trans F.zx,pr⟩)
    rw [←F.stock] at earlier
    obtain ⟨⟨i,b,c⟩,_,rfl⟩ := mem_image.mp earlier
    have axis (v : Bool) : side v (i,b,c)≠false := by
      intro same
      let k : Fin g × Bool := (i,v)
      have inBand : F.label k∈x.primesLE\F.z.primesLE := by
        rw [←F.band]; exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
      obtain ⟨inside,out⟩ := mem_sdiff.mp inBand
      have pr := (Nat.mem_primesLE.mp inside).2
      have big : ¬F.label k≤F.z := fun h => out (Nat.mem_primesLE.mpr ⟨h,pr⟩)
      have zero : side v (i,false,false)=false := by cases v <;> rfl
      have hit := (F.incidence k (i,b,c) (i,false,false)).mpr (Or.inr ⟨rfl,rfl,same.trans zero.symm⟩)
      exact skip _ inside (by simpa only [a,if_neg big,selected,origin] using hit)
    cases b <;> cases c
    · exact (axis false rfl).elim
    · exact (axis true rfl).elim
    · exact (axis false rfl).elim
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have card : left.card≤g := (card_image_le).trans_eq (by simp)
  exact Transfert687.le_Y_of_covered (Bords687.finish_singletons xy a
    (((card_le_card inclusion).trans card).trans reserve))

noncomputable def height (x g : ℕ) := sSup {H : ℕ | Nonempty (Frame x g H)}

theorem upper {x g y : ℕ} (xy : x≤y) (reserve : g≤(y.primesLE\x.primesLE).card) :
    height x g≤Erdos687.Y y := by
  classical
  let A : Set ℕ := {h | Nonempty (Frame x g h)}
  change sSup A≤_
  by_cases hn : A.Nonempty
  · exact csSup_le hn (fun _ ⟨F⟩ => finish F xy reserve)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp

theorem witness {x g H y : ℕ} (F : Frame x g H) (xy : x≤y)
    (reserve : g≤(y.primesLE\x.primesLE).card) : H≤height x g :=
  le_csSup (show BddAbove {h : ℕ | Nonempty (Frame x g h)} from
    ⟨Erdos687.Y y,fun _ ⟨G⟩ => finish G xy reserve⟩) ⟨F⟩

end HauteurCarres687
#print axioms HauteurCarres687.upper
#print axioms HauteurCarres687.witness
