import ReserveComprimee687

namespace AppariementDeuxBords687
open Finset Extension687 CompressionPaquets687

def Paired (L R P : Finset ℕ) (e : ℕ) : Prop :=
  ∃ K ⊆ P, K.card=e ∧ ∃ l r : ℕ → ℕ,
    Set.InjOn l (↑K) ∧ Set.InjOn r (↑K) ∧
    ∀ p ∈ K, l p∈L ∧ r p∈R ∧ l p%p=r p%p

theorem exact_pairs (L R P : Finset ℕ) (e : ℕ) (dis : Disjoint L R)
    (size : L.card+R.card=P.card+e)
    (left : ∀ p ∈ P, ∀ u ∈ L, ∀ v ∈ L, u%p=v%p → u=v)
    (right : ∀ p ∈ P, ∀ u ∈ R, ∀ v ∈ R, u%p=v%p → u=v) :
    Completes (L∪R) P ↔ Paired L R P e := by
  classical
  constructor
  · rintro ⟨a,hit⟩
    let f (n : ℕ) := if h : ∃ p ∈ P, n%p=a p%p then h.choose else 0
    have owns (n : ℕ) (hn : n∈L∪R) : f n∈P ∧ n%(f n)=a (f n)%(f n) := by
      have h := hit n hn
      simpa [f,h] using h.choose_spec
    have injects (S : Finset ℕ) (sub : S⊆L∪R)
        (sep : ∀ p ∈ P, ∀ u ∈ S, ∀ v ∈ S, u%p=v%p → u=v) : Set.InjOn f (↑S) := by
      intro u hu v hv equal
      have ou := owns u (sub hu)
      have ov := owns v (sub hv)
      exact sep (f u) ou.1 u hu v hv (ou.2.trans (by simpa only [equal] using ov.2.symm))
    have il := injects L subset_union_left left
    have ir := injects R subset_union_right right
    have subset : L.image f ∪ R.image f ⊆ P := by
      intro p hp
      rw [←image_union] at hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
      exact (owns n hn).1
    have total := card_union_add_card_inter (L.image f) (R.image f)
    rw [card_image_of_injOn il,card_image_of_injOn ir] at total
    have hcard := card_le_card subset
    obtain ⟨K,sub,count⟩ := exists_subset_card_eq
      (show e ≤ (L.image f ∩ R.image f).card by omega)
    have pre (S : Finset ℕ) (hS : K⊆S.image f) :
        ∃ g : ℕ → ℕ, Set.InjOn g (↑K) ∧ ∀ p ∈ K, g p∈S ∧ f (g p)=p := by
      let g (p : ℕ) := if h : p∈S.image f then (mem_image.mp h).choose else 0
      have good (p : ℕ) (hp : p∈K) : g p∈S ∧ f (g p)=p := by
        have hm := hS hp
        simpa only [g,dif_pos hm] using (mem_image.mp hm).choose_spec
      exact ⟨g,fun p hp q hq eqn => (good p hp).2.symm.trans
        ((congrArg f eqn).trans (good q hq).2),good⟩
    obtain ⟨l,li,lh⟩ := pre L (sub.trans inter_subset_left)
    obtain ⟨r,ri,rh⟩ := pre R (sub.trans inter_subset_right)
    refine ⟨K,fun p hp => subset (mem_union_left _ (mem_inter.mp (sub hp)).1),
      count,l,r,li,ri,?_⟩
    intro p hp
    obtain ⟨hl,fl⟩ := lh p hp
    obtain ⟨hr,fr⟩ := rh p hp
    have u := (owns _ (mem_union_left _ hl)).2
    have v := (owns _ (mem_union_right _ hr)).2
    rw [fl] at u
    rw [fr] at v
    exact ⟨hl,hr,u.trans v.symm⟩
  · rintro ⟨K,sub,count,l,r,il,ir,pairs⟩
    have card := card_union_of_disjoint dis
    apply (ReserveComprimee687.criterion (L∪R) P e e (by omega) le_rfl
      (by have := card_le_card sub; omega)).mpr
    refine ⟨K,sub,count,l,?_⟩
    have ll : K.image l ⊆ L := by
      rintro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact (pairs p hp).1
    have rr : K.image r ⊆ R := by
      rintro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact (pairs p hp).2.1
    have included : K.image l ∪ K.image r ⊆ captured (L∪R) K l := by
      intro n hn
      rcases mem_union.mp hn with h|h
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_union_left _ (pairs p hp).1,p,hp,rfl⟩
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_union_right _ (pairs p hp).2.1,p,hp,(pairs p hp).2.2.symm⟩
    have bound := card_le_card included
    rwa [card_union_of_disjoint (dis.mono ll rr),card_image_of_injOn il,
      card_image_of_injOn ir,count] at bound

end AppariementDeuxBords687
#print axioms AppariementDeuxBords687.exact_pairs
