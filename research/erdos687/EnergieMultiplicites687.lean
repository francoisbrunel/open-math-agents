import Mathlib.Tactic

namespace EnergieMultiplicites687

/-- Multilinear coefficients in the centered indicator basis, in row order. -/
inductive Coeff : List ℚ → Type where
  | leaf (v : ℚ) : Coeff []
  | node {us : List ℚ} (u : ℚ) (a b : Coeff us) : Coeff (u::us)

def sub : {us : List ℚ} → Coeff us → Coeff us → Coeff us
  | _, .leaf a, .leaf b => .leaf (a-b)
  | _, .node u a b, .node _ c d => .node u (sub a c) (sub b d)

def eval : {us : List ℚ} → Coeff us → List Bool → ℚ
  | _, .leaf v, _ => v
  | _, .node u a b, bits => eval a bits.tail +
      (if bits.head? = some true then -1 else u/(1-u))*eval b bits.tail

theorem eval_sub {us : List ℚ} (a b : Coeff us) (bits : List Bool) :
    eval (sub a b) bits = eval a bits - eval b bits := by
  induction a generalizing bits with
  | leaf v => cases b; rfl
  | node u a₀ a₁ ih₀ ih₁ =>
    cases b with
    | node _ b₀ b₁ => simp only [sub,eval,ih₀,ih₁]; ring

def mean : List ℚ → (List Bool → ℚ) → ℚ
  | [], f => f []
  | u::us, f => mean us (fun bits => (1-u)*f (false::bits)+u*f (true::bits))

theorem mean_linear (us : List ℚ) (a b : ℚ) (f g : List Bool → ℚ) :
    mean us (fun t => a*f t+b*g t) = a*mean us f+b*mean us g := by
  induction us generalizing f g with
  | nil => rfl
  | cons u us ih =>
    simp only [mean]
    rw [← ih]
    congr 1
    funext t
    ring

def norm : {us : List ℚ} → Coeff us → ℚ
  | _, .leaf v => v^2
  | _, .node u a b => norm a+(u/(1-u))*norm b

def energy : {us : List ℚ} → Coeff us → ℚ
  | _, .leaf _ => 0
  | _, .node u a b => u*norm (sub a b)+energy a+(u/(1-u))*energy b

def hits : List Bool → ℚ
  | [] => 0
  | t::ts => (if t then 1 else 0)+hits ts

theorem orthogonal (u a b : ℚ) (hu : u≠1) :
    (1-u)*(a+(u/(1-u))*b)^2+u*(a-b)^2 = a^2+(u/(1-u))*b^2 := by
  field_simp [sub_ne_zero.mpr (Ne.symm hu)]
  ring

theorem norm_eq {us : List ℚ} (f : Coeff us) (good : ∀ u ∈ us, u≠1) :
    mean us (fun t => (eval f t)^2) = norm f := by
  induction f with
  | leaf v => rfl
  | @node us u a b ha hb =>
    have tail := fun v (hv : v∈us) => good v (List.mem_cons_of_mem _ hv)
    have one := good u List.mem_cons_self
    simp only [mean,eval,List.tail_cons,List.head?_cons,Bool.false_eq_true,Option.some.injEq,
      if_false,if_true,neg_one_mul,←sub_eq_add_neg]
    calc
      _ = mean us (fun t => 1*(eval a t)^2+(u/(1-u))*(eval b t)^2) := by
        congr 1
        funext t
        simpa using orthogonal u (eval a t) (eval b t) one
      _ = _ := by rw [mean_linear,ha tail,hb tail]; simp [norm]

theorem energy_eq {us : List ℚ} (f : Coeff us) (good : ∀ u ∈ us, u≠1) :
    mean us (fun t => hits t*(eval f t)^2) = energy f := by
  induction f with
  | leaf v => simp [mean,hits,energy]
  | @node us u a b ha hb =>
    have tail := fun v (hv : v∈us) => good v (List.mem_cons_of_mem _ hv)
    have one := good u List.mem_cons_self
    simp only [mean,eval,hits,List.tail_cons,List.head?_cons,Bool.false_eq_true,Option.some.injEq,
      if_false,if_true,neg_one_mul,←sub_eq_add_neg,zero_add]
    calc
      _ = mean us (fun t => u*(eval (sub a b) t)^2 +
            1*(1*(hits t*(eval a t)^2)+(u/(1-u))*(hits t*(eval b t)^2))) := by
        congr 1
        funext t
        rw [eval_sub]
        have id := congrArg (fun v : ℚ => hits t*v) (orthogonal u (eval a t) (eval b t) one)
        linear_combination id
      _ = _ := by
        rw [mean_linear,mean_linear,norm_eq _ tail,ha tail,hb tail]
        simp [energy,add_assoc]

end EnergieMultiplicites687
#print axioms EnergieMultiplicites687.norm_eq
#print axioms EnergieMultiplicites687.energy_eq
