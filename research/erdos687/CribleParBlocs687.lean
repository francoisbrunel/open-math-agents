import Mathlib.Tactic

namespace CribleParBlocs687

def correction {α : Type*} (upper err : α → ℝ) : List α → ℝ
  | [] => 0
  | j::rest => err j*(rest.map upper).prod+upper j*correction upper err rest

/-- Pointwise lower sieve weight from nonnegative upper weights and a
single omitted odd-order term in each prime block. -/
theorem pointwise {α : Type*} (js : List α) (actual upper err : α → ℝ)
    (bounds : ∀ j∈js, 0≤actual j ∧ actual j≤upper j ∧ upper j-actual j≤err j) :
    (js.map actual).prod≤(js.map upper).prod ∧
    (js.map upper).prod-(js.map actual).prod≤correction upper err js := by
  induction js with
  | nil => simp [correction]
  | cons j rest ih =>
    obtain ⟨a,le,e⟩ := bounds j (by simp)
    obtain ⟨le',error⟩ := ih fun k hk => bounds k (by simp [hk])
    have pos : 0≤(rest.map actual).prod := List.prod_nonneg (fun v hv => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
      exact (bounds k (by simp [hk])).1)
    have ep : 0≤err j := by linarith
    simp only [List.map_cons,List.prod_cons,correction]
    refine ⟨mul_le_mul le le' pos (a.trans le),?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left error (a.trans le),
      mul_le_mul_of_nonneg_right e pos,mul_le_mul_of_nonneg_left le' ep]

/-- On the independent model, a summable relative error per block
gives one relative error for the product minorant. -/
theorem relative {α : Type*} (js : List α) (upper err ratio : α → ℝ)
    (bounds : ∀ j∈js, 0≤upper j ∧ err j≤ratio j*upper j) :
    correction upper err js ≤ (js.map ratio).sum*(js.map upper).prod := by
  induction js with
  | nil => simp [correction]
  | cons j rest ih =>
    obtain ⟨u,e⟩ := bounds j (by simp)
    have tail := ih fun k hk => bounds k (by simp [hk])
    have pos : 0≤(rest.map upper).prod := List.prod_nonneg (fun v hv => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
      exact (bounds k (by simp [hk])).1)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,correction]
    nlinarith only [mul_le_mul_of_nonneg_left tail u,mul_le_mul_of_nonneg_right e pos]

end CribleParBlocs687
#print axioms CribleParBlocs687.pointwise
#print axioms CribleParBlocs687.relative
