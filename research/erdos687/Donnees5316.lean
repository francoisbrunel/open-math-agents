import Partition5247
import MultiplicitesTriees687
import Mathlib.Tactic

namespace Certificat5316
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def witnesses : List ℕ :=
  [112,126,198,262,286,370,406,430,442,456,502,532,562,582,
   598,652,828,838,870,882,888,912,940,1000,1002,1060,1066,1098,
   1108,1126,1218,1246,1398,1408,1456,1468,1486,1498,1548,1570,1602,1608,
   1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,
   1956,1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,
   2196,2232,2238,2248,2262,2292,2326,2380,2406,2418,2458,2472,2506,2512,
   2548,2586,2656,2700,2746,2890,2938,2940,2970,2988,2992,3016,3018,3022,
   3030,3078,3090,3096,3106,3120,3192,3222,3250,3292,3312,3330,3360,3388,
   3426,3436,3468,3486,3516,3538,3540,3550,3558,3586,3652,3690,3712,3772,
   3792,3828,3880,3906,3912,3930,3940,3948,3976,3982,4018,4026,4038,4062,
   4066,4096,4132,4150,4170,4192,4266,4270,4332,4408,4440,4686,4702,4726,
   4752,4770,4830,4860,4872,4900,4986,5032,5080,5178,5188,5196,5232,5248,
   5262,5272,5290,5292,5316]

def bound (p : ℕ) := if p=1103 ∨ p=1163 then 1 else 2

private def passes (p : ℕ) : Bool :=
  let l := witnesses.map (· % p)
  MultiplicitesTriees687.runs (bound p) 0 0 (MultiplicitesTriees687.radix 11 l)

private theorem checked_row {p : ℕ} (ok : passes p = true) (r : ℕ) :
    (witnesses.map (· % p)).count r ≤ bound p := by
  let l := witnesses.map (· % p)
  change l.count r ≤ bound p
  rw [← MultiplicitesTriees687.radix_count 11 l r]
  exact MultiplicitesTriees687.count_le ok r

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


theorem row_count {p : ℕ} (hp : p ∈ Enumeration1223.late) (r : ℕ) :
    (witnesses.map (· % p)).count r ≤ bound p :=
  checked_row (List.all_eq_true.mp checked p hp) r

theorem valid : witnesses.all (fun n => decide (1≤n ∧ n≤5316) &&
    !(Partition5247.early.any (Partition5247.hits n))) = true := by decide +kernel

theorem size : witnesses.toFinset.card = 173 := by decide +kernel
theorem cost : (∑ p ∈ Enumeration1223.late.toFinset, bound p)=172 := by decide +kernel

end Certificat5316
