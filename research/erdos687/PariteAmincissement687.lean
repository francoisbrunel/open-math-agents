import Mathlib.Tactic

namespace PariteAmincissement687

/-- The even-degree and odd-degree parts of a polynomial with
nonnegative coefficients are built by multiplying by each (r + t). -/
def split : List ℚ → ℚ → ℚ × ℚ
  | [], _ => (1,0)
  | r :: rs, t =>
    let e := split rs t
    (r*e.1+t*e.2, r*e.2+t*e.1)

theorem sum_parts (rs : List ℚ) (t : ℚ) :
    (split rs t).1+(split rs t).2 = (rs.map (fun r => r+t)).prod := by
  induction rs with
  | nil => simp [split]
  | cons r rs ih => simp only [split,List.map_cons,List.prod_cons,← ih]; ring

theorem difference (rs : List ℚ) (t : ℚ) :
    (split rs t).1-(split rs t).2 = (rs.map (fun r => r-t)).prod := by
  induction rs with
  | nil => simp [split]
  | cons r rs ih => simp only [split,List.map_cons,List.prod_cons,← ih]; ring

theorem same (rs : List ℚ) {t : ℚ} (ht : t ∈ rs) :
    (split rs t).1 = (split rs t).2 := by
  apply sub_eq_zero.mp
  rw [difference]
  induction rs with
  | nil => simp at ht
  | cons r rs ih =>
    rcases List.mem_cons.mp ht with eq|tail
    · subst r; simp
    · simp [ih tail]

theorem at_zero (rs : List ℚ) : split rs 0 = (rs.prod,0) := by
  induction rs with
  | nil => simp [split]
  | cons r rs ih => simp [split,ih]

/-- These two histograms have equal total mass and identical positive
samples, although exactly one of them has a nonzero zero-hit count
when the nodes are positive. Clearing denominators gives integer counts. -/
theorem indistinguishable (ts : List ℚ) :
    split (1::ts) 1 = ((ts.map (·+1)).prod,(ts.map (·+1)).prod) ∧
    split (1::ts) 0 = (ts.prod,0) ∧
    ∀ t ∈ ts, (split (1::ts) t).1 = (split (1::ts) t).2 := by
  refine ⟨?_,by simpa using at_zero (1::ts),fun t ht => same _ (List.mem_cons_of_mem _ ht)⟩
  have h := sum_parts ts 1
  apply Prod.ext <;> simp only [split,one_mul] <;> linarith

end PariteAmincissement687
#print axioms PariteAmincissement687.indistinguishable
