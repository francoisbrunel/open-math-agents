import HauteurCarres687

namespace DeficitCarres687
open Finset HauteurCarres687

variable {x g H : ℕ}

def row (F : Frame x g H) (a : ℕ → ℕ) (i : Fin g) (b : Bool) : Finset (Vertex g) :=
  univ.filter fun m => F.point m % F.label (i,b)=a (F.label (i,b)) % F.label (i,b)

private theorem relation (F : Frame x g H) (a : ℕ → ℕ) (i : Fin g) (b : Bool)
    {m n : Vertex g} (hm : m∈row F a i b) (hn : n∈row F a i b) :
    m=n ∨ (m.1=i ∧ n.1=i ∧ side b m=side b n) :=
  (F.incidence (i,b) m n).mp ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

private theorem own (F : Frame x g H) (a : ℕ → ℕ) (i : Fin g) (b : Bool)
    (two : 2≤(row F a i b).card) :
    ∃ m∈row F a i b, m.1=i := by
  obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp (show 1<(row F a i b).card by omega)
  exact ⟨m,hm,((relation F a i b hm hn).resolve_left ne).1⟩

private theorem cap (F : Frame x g H) (a : ℕ → ℕ) (i : Fin g) (b : Bool) :
    (row F a i b).card≤2 := by
  by_cases two : 2≤(row F a i b).card
  · obtain ⟨⟨j,r,c⟩,hm,eqn⟩ := own F a i b two
    change j=i at eqn
    subst j
    cases b
    · have sub : row F a i false ⊆ {(i,false,c),(i,true,c)} := by
        rintro ⟨k,s,t⟩ hn
        have h := relation F a i false hn hm
        simp [side] at h
        cases s <;> simp_all <;> tauto
      exact (card_le_card sub).trans (by simp)
    · have sub : row F a i true ⊆ {(i,r,false),(i,r,true)} := by
        rintro ⟨k,s,t⟩ hn
        have h := relation F a i true hn hm
        simp [side] at h
        cases t <;> simp_all <;> tauto
      exact (card_le_card sub).trans (by simp)
  · omega

theorem pair (F : Frame x g H) (a : ℕ → ℕ) (i : Fin g) :
    (row F a i false ∪ row F a i true).card≤3 := by
  have hp := cap F a i false
  have hq := cap F a i true
  have total := card_union_add_card_inter (row F a i false) (row F a i true)
  by_cases p : 2≤(row F a i false).card
  · by_cases q : 2≤(row F a i true).card
    · obtain ⟨m,hm,em⟩ := own F a i false p
      obtain ⟨n,hn,en⟩ := own F a i true q
      let c : Vertex g := (i,n.2.1,m.2.2)
      have meet : c ∈ row F a i false ∩ row F a i true := by
        apply mem_inter.mpr
        constructor
        · exact mem_filter.mpr ⟨mem_univ _, ((F.incidence _ c m).mpr
            (Or.inr ⟨rfl,em,rfl⟩)).trans (mem_filter.mp hm).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, ((F.incidence _ c n).mpr
            (Or.inr ⟨rfl,en,rfl⟩)).trans (mem_filter.mp hn).2⟩
      have pos := card_pos.mpr (show (row F a i false ∩ row F a i true).Nonempty from ⟨c,meet⟩)
      omega
    · omega
  · omega

theorem deficit (F : Frame x g H) (a : ℕ → ℕ) :
    g≤((univ : Finset (Vertex g)) \ univ.biUnion
      (fun i => row F a i false ∪ row F a i true)).card := by
  classical
  rw [card_sdiff_of_subset (subset_univ _)]
  have capAll := (card_biUnion_le (s := univ) (t := fun i => row F a i false ∪ row F a i true)).trans
    (sum_le_sum (fun i _ => pair F a i))
  simp [Vertex] at capAll ⊢
  omega

end DeficitCarres687
#print axioms DeficitCarres687.pair
#print axioms DeficitCarres687.deficit
