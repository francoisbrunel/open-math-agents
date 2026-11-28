import Std

namespace MultiplicitesTriees687

/-- Explicit finite radix partition with no opaque sorting primitive. -/
def radix : Nat → List Nat → List Nat
  | 0, l => l
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::xs =>
    let l := x::y::xs
    radix k (l.filter fun a => !(a.testBit k)) ++
    radix k (l.filter fun a => a.testBit k)

private theorem partition_count (l : List Nat) (k r : Nat) :
    (l.filter (fun a => !(a.testBit k))).count r +
    (l.filter (fun a => a.testBit k)).count r = l.count r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases bit : a.testBit k <;>
      simp only [List.filter_cons, bit, Bool.not_true, Bool.not_false, if_true,
        Bool.false_eq_true, if_false, List.count_cons] <;> omega

theorem radix_count (k : Nat) (l : List Nat) (r : Nat) :
    (radix k l).count r = l.count r := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [radix, List.count_append, ih]
        exact partition_count _ _ _

/-- Verify a nondecreasing sequence and bound every run length. -/
def runs (cap prev used : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    let next := if x = prev then used + 1 else 1
    decide (prev ≤ x ∧ next ≤ cap) && runs cap x next xs

private def past (cap prev used r : Nat) :=
  if r < prev then cap else if r = prev then used else 0

private theorem limit {l : List Nat} {cap prev used : Nat} (room : used ≤ cap)
    (ok : runs cap prev used l = true) (r : Nat) :
    l.count r + past cap prev used r ≤ cap := by
  induction l generalizing prev used with
  | nil =>
    by_cases h : r < prev <;> by_cases e : r = prev <;> simp [past, h, e, room]
  | cons x xs ih =>
    simp only [runs, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ord, bound⟩, tail⟩ := ok
    have step := ih bound tail
    by_cases rx : r = x
    · subst x
      by_cases e : r = prev <;> by_cases h : r < prev <;>
        simp [past, e, h] at step ⊢ <;> omega
    · by_cases e : r = prev
      · subst r
        have h : prev < x := by omega
        simp [past, h, rx, Ne.symm rx, List.count_cons] at step ⊢
        omega
      · by_cases h : r < x <;> by_cases k : r < prev <;>
          simp [past, List.count_cons, h, k, e, rx, Ne.symm rx] at step ⊢ <;> omega

theorem count_le {l : List Nat} {cap : Nat} (ok : runs cap 0 0 l = true) (r : Nat) :
    l.count r ≤ cap := by
  have h := limit (Nat.zero_le cap) ok r
  omega

end MultiplicitesTriees687
