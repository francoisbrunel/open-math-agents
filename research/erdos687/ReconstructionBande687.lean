import Mathlib.Tactic

namespace ReconstructionBande687
noncomputable section
open Finset

def state (t : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x n + t*state t x n

def step (t : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -t*((1-t^2)*state t x n-t*x n)

def impulse (n : ℕ) : ℝ := if n = 0 then 1 else 0

def residual : List ℝ → ℕ → ℝ
  | [] => impulse
  | t :: ts => step t (residual ts)

theorem energy (t : ℝ) (x : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ range K, (step t x n)^2) + t^2*(1-t^2)*(state t x K)^2 =
      t^2 * ∑ n ∈ range K, (x n)^2 := by
  induction K with
  | zero => simp [state]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    simp only [step,state] at ⊢
    simp only [step] at ih
    linear_combination ih

theorem contraction (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (K : ℕ) :
    ∑ n ∈ range K, (residual ts n)^2 ≤ ts.prod^2 := by
  induction ts with
  | nil =>
    cases K <;> simp [residual,impulse]
  | cons t ts ih =>
    have ht' := ht t (by simp)
    have tail := ih fun s h => ht s (List.mem_cons_of_mem _ h)
    have eq := energy t (residual ts) K
    change (∑ n ∈ range K, (step t (residual ts) n)^2) ≤ (t*ts.prod)^2
    have loss : 0 ≤ t^2*(1-t^2)*(state t (residual ts) K)^2 := by
      apply mul_nonneg _ (sq_nonneg _)
      have nz : 0 ≤ (1-t)*(1+t) := mul_nonneg (sub_nonneg.mpr ht'.2) (by linarith [ht'.1])
      exact mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [eq,loss,mul_le_mul_of_nonneg_left tail (sq_nonneg t)]

theorem pointwise (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (k : ℕ) :
    |residual ts k| ≤ ts.prod := by
  have term := single_le_sum (s := range (k+1)) (f := fun j => (residual ts j)^2)
    (fun j _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self k))
  have total := term.trans (contraction ts ht (k+1))
  have pos := List.prod_nonneg (fun t h => (ht t h).1)
  exact (sq_le_sq.mp total).trans_eq (abs_of_nonneg pos)

theorem recurrence (t : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    step t x (n+1) = t*step t x n-t*x n+t^2*x (n+1) := by
  simp only [step,state]; ring

theorem at_impulse (t : ℝ) (n : ℕ) :
    step t impulse n = impulse n - (1-t^2)*t^n := by
  induction n with
  | zero => simp [step,state,impulse]; ring
  | succ n ih =>
    rw [recurrence,ih,pow_succ]
    simp only [impulse, Nat.succ_ne_zero, ite_false]
    ring

theorem at_atom (t s : ℝ) (ne : t ≠ s) (n : ℕ) :
    step t (fun k => s^k) n =
      t*(1-t*s)/(t-s)*s^n - t*(1-t^2)/(t-s)*t^n := by
  have h : t-s ≠ 0 := sub_ne_zero.mpr ne
  induction n with
  | zero => simp [step,state]; field_simp [h]; ring
  | succ n ih =>
    rw [recurrence,ih,pow_succ,pow_succ]
    field_simp [h]
    ring

private theorem step_sub (t : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    step t (fun k => f k-g k) n = step t f n-step t g n := by
  induction n with
  | zero => simp [step,state]; ring
  | succ n ih => simp only [recurrence,ih]; ring

private theorem step_add (t : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    step t (fun k => f k+g k) n = step t f n+step t g n := by
  induction n with
  | zero => simp [step,state]; ring
  | succ n ih => simp only [recurrence,ih]; ring

private theorem step_scale (t a : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    step t (fun k => a*f k) n = a*step t f n := by
  induction n with
  | zero => simp [step,state]; ring
  | succ n ih => simp only [recurrence,ih]; ring

private theorem step_sum {ι : Type*} (t : ℝ) (S : Finset ι) (f : ι → ℕ → ℝ) (n : ℕ) :
    step t (fun k => ∑ s ∈ S, f s k) n = ∑ s ∈ S, step t (f s) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := step_scale t 0 impulse n
    simpa using h
  | @insert a S ha ih => simp_rw [sum_insert ha,step_add,ih]

/-- Every distinct list admits reconstruction using only its own nodes. -/
theorem representation (ts : List ℝ) (distinct : ts.Nodup) :
    ∃ w : ℝ → ℝ, ∀ n, residual ts n = impulse n - ∑ s ∈ ts.toFinset, w s*s^n := by
  classical
  induction ts with
  | nil => exact ⟨fun _ => 0,fun _ => by simp [residual]⟩
  | cons t ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨w,rep⟩ := ih tail
    let A (s : ℝ) := t*(1-t*s)/(t-s)
    let B (s : ℝ) := t*(1-t^2)/(t-s)
    let c := 1-t^2-∑ s ∈ ts.toFinset, w s*B s
    refine ⟨fun s => if s=t then c else w s*A s,?_⟩
    intro n
    have f : residual ts = fun k => impulse k-∑ s ∈ ts.toFinset, w s*s^k := funext rep
    have no : t ∉ ts.toFinset := by simpa using fresh
    change step t (residual ts) n = _
    rw [f,step_sub,at_impulse,step_sum,List.toFinset_cons,sum_insert no]
    simp only [eq_self,ite_true]
    have terms : (∑ s ∈ ts.toFinset, step t (fun k => w s*s^k) n) =
        (∑ s ∈ ts.toFinset, w s*A s*s^n) - (∑ s ∈ ts.toFinset, w s*B s)*t^n := by
      rw [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro s hs
      have ne : t ≠ s := fun eq => no (eq ▸ hs)
      rw [step_scale,at_atom t s ne]
      dsimp [A,B]; ring
    rw [terms]
    have old : (∑ s ∈ ts.toFinset, (if s=t then c else w s*A s)*s^n) =
        ∑ s ∈ ts.toFinset, w s*A s*s^n := sum_congr rfl fun s hs => by
      have ne : s ≠ t := fun eq => no (eq ▸ hs)
      simp [ne]
    rw [old]
    dsimp only [c]; ring

/-- Apply a residual certificate to an arbitrary weighted hit histogram. -/
theorem recover {α : Type*} (S : Finset α) (z : α → ℕ) (mass : α → ℝ)
    (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (A : Finset ℝ) (w : ℝ → ℝ)
    (rep : ∀ k, residual ts k = impulse k - ∑ t ∈ A, w t*t^k) :
    |(∑ n ∈ S, mass n * impulse (z n)) -
      ∑ t ∈ A, w t * ∑ n ∈ S, mass n * t^(z n)| ≤
      (∑ n ∈ S, |mass n|)*ts.prod := by
  have eqn : (∑ n ∈ S, mass n * impulse (z n)) -
      (∑ t ∈ A, w t * ∑ n ∈ S, mass n * t^(z n)) =
      ∑ n ∈ S, mass n*residual ts (z n) := by
    simp_rw [rep,mul_sub,mul_sum,sum_sub_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl (fun t _ => by ring)
  rw [eqn,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro n _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (pointwise ts ht _) (abs_nonneg _)

/-- One choice of weights, fixed before the interval or profile is
known, estimates the zero-hit mass of every finite signed histogram. -/
theorem uniform_grid (ts : List ℝ) (distinct : ts.Nodup)
    (ht : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) :
    ∃ w : ℝ → ℝ, ∀ (S : Finset ℕ) (mass : ℕ → ℝ),
      |(∑ k ∈ S, mass k * impulse k) -
        ∑ t ∈ ts.toFinset, w t * ∑ k ∈ S, mass k*t^k| ≤
        (∑ k ∈ S, |mass k|)*ts.prod := by
  obtain ⟨w,hw⟩ := representation ts distinct
  exact ⟨w,fun S mass => recover S id mass ts ht ts.toFinset w hw⟩

end
end ReconstructionBande687
#print axioms ReconstructionBande687.energy
#print axioms ReconstructionBande687.pointwise
#print axioms ReconstructionBande687.at_impulse
#print axioms ReconstructionBande687.at_atom
#print axioms ReconstructionBande687.representation
#print axioms ReconstructionBande687.recover
#print axioms ReconstructionBande687.uniform_grid
