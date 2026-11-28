import Partition5247
import MultiplicitesTriees687

namespace CoupeRelevee5292
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

/-- Repetitions give an integer weight of two to three positions. -/
def stock : List ℕ :=
  [112,126,198,262,286,346,370,406,442,456,502,532,562,
   582,598,652,672,780,828,838,870,882,888,912,940,1000,
   1002,1002,1060,1066,1098,1108,1126,1246,1398,1408,1456,1468,1486,
   1498,1548,1570,1602,1608,1680,1738,1752,1756,1762,1792,1798,1800,
   1816,1830,1840,1872,1900,1956,1972,2016,2032,2056,2070,2106,2110,
   2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292,2326,
   2380,2406,2418,2458,2472,2506,2512,2512,2548,2586,2656,2700,2746,
   2890,2938,2940,2970,2988,2992,3016,3018,3022,3030,3090,3096,3106,
   3120,3192,3208,3222,3250,3292,3312,3330,3360,3426,3436,3468,3486,
   3516,3538,3540,3550,3558,3586,3652,3652,3690,3772,3792,3828,3880,
   3906,3912,3930,3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,
   4132,4150,4170,4192,4266,4270,4332,4396,4402,4408,4432,4440,4686,
   4702,4726,4752,4770,4830,4860,4872,4900,5032,5080,5178,5188,5196,
   5232,5248,5262,5272,5290,5292]

def escapes : List (ℕ × ℕ) :=
  [(643,359),(691,197),(709,385),(743,680),(757,241),
   (787,215),(827,175),(829,25),(877,758),(911,8),
   (1087,338),(1103,1002),(1129,254),(1193,126),(1217,1002)]

def allowed (p r : ℕ) : Bool :=
  (p != 821 || r == 104) && !escapes.contains (p,r)

def cap (p : ℕ) : ℕ := if p = 821 then 0 else if p = 631 ∨ p = 773 then 3 else 2

private def passes (p : ℕ) : Bool :=
  let allowedResidues := (stock.map (· % p)).filter (allowed p)
  MultiplicitesTriees687.runs (cap p) 0 0 (MultiplicitesTriees687.radix 11 allowedResidues)

private theorem row {p r : ℕ} (hp : passes p = true) (hr : allowed p r = true) :
    (stock.map (· % p)).count r ≤ cap p := by
  let L := (stock.map (· % p)).filter (allowed p)
  have h := MultiplicitesTriees687.count_le (l := MultiplicitesTriees687.radix 11 L) hp r
  rw [MultiplicitesTriees687.radix_count] at h
  simpa [L, List.count_filter, hr] using h

private theorem batch0 : ([619,631,641,643,647,653,659,661] : List ℕ).all passes = true := by decide +kernel
private theorem batch1 : ([673,677,683,691,701,709,719,727] : List ℕ).all passes = true := by decide +kernel
private theorem batch2 : ([733,739,743,751,757,761,769,773] : List ℕ).all passes = true := by decide +kernel
private theorem batch3 : ([787,797,809,811,821,823,827,829] : List ℕ).all passes = true := by decide +kernel
private theorem batch4 : ([839,853,857,859,863,877,881,883] : List ℕ).all passes = true := by decide +kernel
private theorem batch5 : ([887,907,911,919,929,937,941,947] : List ℕ).all passes = true := by decide +kernel
private theorem batch6 : ([953,967,971,977,983,991,997,1009] : List ℕ).all passes = true := by decide +kernel
private theorem batch7 : ([1013,1019,1021,1031,1033,1039,1049,1051] : List ℕ).all passes = true := by decide +kernel
private theorem batch8 : ([1061,1063,1069,1087,1091,1093,1097,1103] : List ℕ).all passes = true := by decide +kernel
private theorem batch9 : ([1109,1117,1123,1129,1151,1153,1163,1171] : List ℕ).all passes = true := by decide +kernel
private theorem batch10 : ([1181,1187,1193,1201,1213,1217,1223] : List ℕ).all passes = true := by decide +kernel

private theorem checked : Enumeration1223.late.all passes = true := by
  rw [show Enumeration1223.late = [619,631,641,643,647,653,659,661] ++ [673,677,683,691,701,709,719,727] ++ [733,739,743,751,757,761,769,773] ++ [787,797,809,811,821,823,827,829] ++ [839,853,857,859,863,877,881,883] ++ [887,907,911,919,929,937,941,947] ++ [953,967,971,977,983,991,997,1009] ++ [1013,1019,1021,1031,1033,1039,1049,1051] ++ [1061,1063,1069,1087,1091,1093,1097,1103] ++ [1109,1117,1123,1129,1151,1153,1163,1171] ++ [1181,1187,1193,1201,1213,1217,1223] by rfl]
  simp only [List.all_append,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,Bool.and_self]



private theorem valid : stock.all (fun n => decide (1 ≤ n ∧ n ≤ 5292) &&
    !(Partition5247.early.any (Partition5247.hits n))) = true := by decide +kernel

private theorem demand : stock.length = 175 := by decide +kernel
private theorem budget : (∑ p ∈ Enumeration1223.late.toFinset, cap p) = 174 := by decide +kernel

private theorem cover_count (P : Finset ℕ) (a : ℕ → ℕ) (W : List ℕ)
    (cover : ∀ n ∈ W, ∃ p ∈ P, n % p = a p % p) :
    W.length ≤ ∑ p ∈ P, (W.map (· % p)).count (a p % p) := by
  induction W with
  | nil => simp
  | cons n W ih =>
    obtain ⟨p,hp,hit⟩ := cover n (by simp)
    have rest := ih (fun k hk => cover k (List.mem_cons_of_mem _ hk))
    have one : (1 : ℕ) ≤ ∑ q ∈ P, (if n % q = a q % q then 1 else 0) := by
      have single := single_le_sum (f := fun q => if n % q = a q % q then (1 : ℕ) else 0)
        (fun q _ => Nat.zero_le _) hp
      simpa [hit] using single
    simp only [List.length_cons, List.map_cons, List.count_cons, beq_iff_eq, sum_add_distrib]
    omega

/-- Every cover of this fixed-prefix interval using 104 modulo 821 has
to select at least one of the fifteen explicitly listed escape rows. -/
theorem must_escape (a : ℕ → ℕ) (pivot : a 821 % 821 = 104)
    (cover : ∀ n ∈ Icc 1 5292, Partition5247.early.any (Partition5247.hits n) = true ∨
      ∃ p ∈ Enumeration1223.late, n % p = a p % p) :
    ∃ p ∈ Enumeration1223.late, (p, a p % p) ∈ escapes := by
  by_contra! no
  let P := Enumeration1223.late.toFinset
  have allAllowed (p) (hp : p ∈ P) : allowed p (a p % p) = true := by
    have avoid := no p (List.mem_toFinset.mp hp)
    by_cases eq : p = 821
    · subst p
      simp [allowed, pivot, pivot ▸ avoid]
    · simp [allowed, eq, avoid]
  have atStock (n) (hn : n ∈ stock) : ∃ p ∈ P, n % p = a p % p := by
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid n hn)
    obtain before | ⟨p,hp,hit⟩ := cover n (mem_Icc.mpr (of_decide_eq_true ok.1))
    · simp [before] at ok
    · exact ⟨p,List.mem_toFinset.mpr hp,hit⟩
  have lower := cover_count P a stock atStock
  have upper : (∑ p ∈ P, (stock.map (· % p)).count (a p % p)) ≤ ∑ p ∈ P, cap p :=
    sum_le_sum fun p hp => row (List.all_eq_true.mp checked p (List.mem_toFinset.mp hp)) (allAllowed p hp)
  have impossible := lower.trans upper
  change stock.length ≤ ∑ p ∈ Enumeration1223.late.toFinset, cap p at impossible
  rw [demand, budget] at impossible
  omega

end CoupeRelevee5292
#print axioms CoupeRelevee5292.must_escape

