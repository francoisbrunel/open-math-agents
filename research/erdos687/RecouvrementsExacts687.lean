import Mathlib.Data.Nat.Choose.Basic

namespace RecouvrementsExacts687

/-- Two consecutive intersection moments bound the indicator of an
exact hit count. The rearranged form also applies to natural weights. -/
theorem exact_hits (d h : ℕ) :
    d.choose h ≤ (if d = h then 1 else 0) + d.choose (h+1) * (h+1) := by
  by_cases same : d = h
  · subst d
    simp
  rw [if_neg same, Nat.zero_add]
  by_cases small : d < h
  · simp [Nat.choose_eq_zero_of_lt small]
  have enough : 1 ≤ d-h := by omega
  have identity := Nat.choose_mul (n := d) (k := h+1) (s := h) (by omega)
  rw [Nat.choose_succ_self_right, show h+1-h=1 by omega, Nat.choose_one_right] at identity
  calc
    d.choose h = d.choose h * 1 := (Nat.mul_one _).symm
    _ ≤ d.choose h * (d-h) := Nat.mul_le_mul_left _ enough
    _ = _ := identity.symm

end RecouvrementsExacts687
#print axioms RecouvrementsExacts687.exact_hits
