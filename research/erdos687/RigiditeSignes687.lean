import Mathlib.Tactic

namespace RigiditeSignes687

abbrev Rows := List (ℕ × ℕ)

def positive (j : ℕ) (r : ℕ × ℕ) : Bool := j%r.1 == r.2
def negative (j : ℕ) (r : ℕ × ℕ) : Bool := (r.1-j%r.1)%r.1 == r.2

/-- Keep or reflect each planted residue. Both positions j and -j must be hit. -/
def both (rows : Rows) (j : ℕ) (f : ℕ → Bool) : Bool :=
  rows.any (fun r => if f r.1 then positive j r else negative j r) &&
    rows.any (fun r => if f r.1 then negative j r else positive j r)

inductive Tree
  | leaf (p : ℕ)
  | join (j : ℕ) (left right : Tree)
  deriving Inhabited

def Tree.labels : Tree → List ℕ
  | .leaf p => [p]
  | .join _ a b => a.labels ++ b.labels

def link (rows : Rows) (j : ℕ) (a b : Tree) : Bool :=
  rows.all fun r => (!positive j r || a.labels.contains r.1) &&
    (!negative j r || b.labels.contains r.1)

def Tree.check (rows : Rows) (h : ℕ) : Tree → Bool
  | .leaf _ => true
  | .join j a b => decide (0<j ∧ j≤h) && link rows j a b && a.check rows h && b.check rows h

private theorem agrees {rows : Rows} {j : ℕ} {f : ℕ → Bool} {s t : Bool}
    (cov : both rows j f=true)
    (left : ∀ r ∈ rows, positive j r=true → f r.1=s)
    (right : ∀ r ∈ rows, negative j r=true → f r.1=t) : s=t := by
  simp only [both,Bool.and_eq_true] at cov
  obtain ⟨one,two⟩ := cov
  obtain ⟨a,ha,A⟩ := List.any_eq_true.mp one
  obtain ⟨b,hb,B⟩ := List.any_eq_true.mp two
  by_cases fa : f a.1=true <;> by_cases fb : f b.1=true <;>
    simp [fa,fb] at A B <;>
    grind

theorem uniform (tree : Tree) {rows : Rows} {h : ℕ} (f : ℕ → Bool)
    (cert : tree.check rows h=true) (covered : ∀ j, 0<j → j≤h → both rows j f=true) :
    ∃ b, ∀ p ∈ tree.labels, f p=b := by
  induction tree with
  | leaf p => exact ⟨f p,by simp [Tree.labels]⟩
  | join j a b ai bi =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨⟨jp,jh⟩,site⟩,ca⟩,cb⟩ := cert
    obtain ⟨s,as⟩ := ai ca
    obtain ⟨t,bt⟩ := bi cb
    have hit (r) (hr : r∈rows) := List.all_eq_true.mp site r hr
    have same : s=t := by
      apply agrees (covered j jp jh)
      · intro r hr yes
        apply as
        have bound := hit r hr
        simp only [Bool.and_eq_true] at bound
        simpa [yes] using bound.1
      · intro r hr yes
        apply bt
        have bound := hit r hr
        simp only [Bool.and_eq_true] at bound
        simpa [yes] using bound.2
    subst t
    exact ⟨s,fun p hp => (List.mem_append.mp hp).elim (as p) (bt p)⟩

theorem both_congr {rows : Rows} {f g : ℕ → Bool} (eqn : ∀ r ∈ rows, f r.1=g r.1) (j : ℕ) :
    both rows j f=both rows j g := by
  unfold both
  have same (a b : ℕ × ℕ → Bool) (ok : ∀ r ∈ rows, a r=b r) : rows.any a=rows.any b := by
    clear eqn
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.any_cons]
      rw [ok r (by simp),ih (fun t ht => ok t (by simp [ht]))]
  congr 1 <;> apply same <;> intro r hr <;> rw [eqn r hr]

end RigiditeSignes687
#print axioms RigiditeSignes687.uniform
