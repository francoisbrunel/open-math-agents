import CapaciteTrie687
import Enumeration1223

namespace PoidsExtension131
open ChargePonderee687
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def sites : Table :=
  [(112,36),(118,69),(198,36),(262,100),(406,84),(442,80),(456,100),(502,84),
   (532,70),(562,77),(598,98),(652,63),(828,53),(838,36),(882,67),(888,36),
   (912,62),(940,55),(1000,62),(1002,46),(1066,23),(1098,100),(1108,100),(1126,18),
   (1218,100),(1246,64),(1398,87),(1456,55),(1468,72),(1486,58),(1498,12),(1548,100),
   (1570,68),(1602,100),(1650,65),(1680,38),(1738,62),(1746,81),(1756,99),(1762,40),
   (1798,57),(1816,94),(1830,80),(1840,100),(1872,68),(1956,46),(1972,100),(2016,33),
   (2032,84),(2056,100),(2070,67),(2106,71),(2152,93),(2158,67),(2166,68),(2170,68),
   (2190,66),(2196,33),(2232,100),(2238,64),(2248,93),(2262,77),(2292,40),(2326,85),
   (2380,100),(2418,57),(2458,82),(2472,55),(2586,81),(2746,100),(2890,67),(2938,93),
   (2940,39),(2970,64),(2988,68),(2992,42),(3016,61),(3018,47),(3022,100),(3096,100),
   (3120,89),(3192,77),(3208,54),(3222,64),(3250,100),(3292,56),(3312,79),(3330,42),
   (3360,82),(3388,54),(3426,53),(3468,77),(3486,37),(3516,96),(3538,98),(3540,100),
   (3550,83),(3558,54),(3586,100),(3652,56),(3690,45),(3772,37),(3828,69),(3880,71),
   (3906,44),(3912,70),(3940,74),(3948,60),(3976,55),(3982,67),(4018,60),(4062,44),
   (4096,72),(4150,96),(4170,16),(4192,56),(4266,16),(4270,100),(4332,71),(4402,67),
   (4408,34),(4440,53),(4686,43),(4702,100),(4726,37),(4752,44),(4770,52),(4830,75),
   (4860,18),(4900,44),(5032,56),(5080,20),(5188,36),(5196,38),(5248,90),(5262,77)]
def earlyRows : Table :=
  [(2,1),(3,2),(5,4),(7,4),(11,6),(13,5),(17,8),(19,3),
   (23,12),(29,8),(31,28),(37,9),(41,13),(43,5),(47,16),(53,19),
   (59,33),(61,6),(67,30),(71,24),(73,17),(79,6),(83,66),(89,25),
   (97,25),(101,7),(103,52),(107,35),(109,4),(113,40),(127,43),(131,31),
   (137,10),(139,82),(149,16),(151,16),(157,122),(163,53),(167,14),(173,152),
   (179,103),(181,156),(191,144),(193,34),(197,41),(199,192),(211,146),(223,164),
   (227,122),(229,31),(233,207),(239,78),(241,82),(251,142),(257,88),(263,132),
   (269,45),(271,6),(277,25),(281,133),(283,26),(293,110),(307,22),(311,52),
   (313,140),(317,127),(331,168),(337,272),(347,152),(349,201),(353,167),(359,65),
   (367,76),(373,326),(379,170),(383,12),(389,229),(397,132),(401,363),(409,317),
   (419,412),(421,366),(431,180),(433,270),(439,106),(443,190),(449,352),(457,208),
   (461,79),(463,279),(467,374),(479,378),(487,175),(491,158),(499,418),(503,157),
   (509,464),(521,331),(523,472),(541,36),(547,100),(557,362),(563,388),(569,51),
   (571,67),(577,376),(587,486),(593,448),(599,202),(601,127),(607,374),(613,356),
   (617,191),(619,554),(631,346),(641,126),(643,577),(647,201),(653,494),(659,582),
   (661,430),(673,387),(677,370),(683,651),(691,583),(701,286),(709,385),(719,672),
   (727,143),(733,47),(739,331)]

private def within (q : ℕ × ℕ) : Bool :=
  decide (0 < q.1 ∧ q.1 ≤ 2^11 ∧
    CapaciteTrie687.peak (CapaciteTrie687.histogram 11 q.1 sites) ≤ q.2)
private def c0 : Table := [(743,125),(751,154),(757,137),(761,131)]
private theorem ok0 : c0.all within = true := by decide +kernel
private def c1 : Table := [(769,138),(773,145),(787,142),(797,129)]
private theorem ok1 : c1.all within = true := by decide +kernel
private def c2 : Table := [(809,148),(811,145),(821,136),(823,137)]
private theorem ok2 : c2.all within = true := by decide +kernel
private def c3 : Table := [(827,142),(829,137),(839,151),(853,135)]
private theorem ok3 : c3.all within = true := by decide +kernel
private def c4 : Table := [(857,168),(859,154),(863,100),(877,137)]
private theorem ok4 : c4.all within = true := by decide +kernel
private def c5 : Table := [(881,139),(883,120),(887,142),(907,137)]
private theorem ok5 : c5.all within = true := by decide +kernel
private def c6 : Table := [(911,144),(919,118),(929,136),(937,153)]
private theorem ok6 : c6.all within = true := by decide +kernel
private def c7 : Table := [(941,100),(947,143),(953,138),(967,144)]
private theorem ok7 : c7.all within = true := by decide +kernel
private def c8 : Table := [(971,117),(977,129),(983,100),(991,135)]
private theorem ok8 : c8.all within = true := by decide +kernel
private def c9 : Table := [(997,107),(1009,109),(1013,155),(1019,200)]
private theorem ok9 : c9.all within = true := by decide +kernel
private def c10 : Table := [(1021,112),(1031,120),(1033,144),(1039,102)]
private theorem ok10 : c10.all within = true := by decide +kernel
private def c11 : Table := [(1049,100),(1051,109),(1061,123),(1063,100)]
private theorem ok11 : c11.all within = true := by decide +kernel
private def c12 : Table := [(1069,100),(1087,138),(1091,136),(1093,100)]
private theorem ok12 : c12.all within = true := by decide +kernel
private def c13 : Table := [(1097,156),(1103,100),(1109,100),(1117,100)]
private theorem ok13 : c13.all within = true := by decide +kernel
private def c14 : Table := [(1123,138),(1129,137),(1151,105),(1153,143)]
private theorem ok14 : c14.all within = true := by decide +kernel
private def c15 : Table := [(1163,121),(1171,138),(1181,136),(1187,155)]
private theorem ok15 : c15.all within = true := by decide +kernel
private def c16 : Table := [(1193,100),(1201,100),(1213,145),(1217,167)]
private theorem ok16 : c16.all within = true := by decide +kernel
private def c17 : Table := [(1223,137)]
private theorem ok17 : c17.all within = true := by decide +kernel

def tailRows : Table := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17
private theorem capacities : tailRows.all within = true := by
  simp only [tailRows, List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,Bool.and_self]

private theorem label_split (p : ℕ) (hp : p ∈ Nat.primesLE 1223) :
    (∃ q ∈ earlyRows, q.1 = p) ∨ (∃ q ∈ tailRows, q.1 = p) := by
  have eq : earlyRows.map Prod.fst ++ tailRows.map Prod.fst =
      Enumeration1223.early ++ Enumeration1223.late := by decide +kernel
  have mem : p ∈ Enumeration1223.early ++ Enumeration1223.late := by
    by_cases he : p ∈ Nat.primesLE 617
    · exact List.mem_append_left _ (List.mem_toFinset.mp (by rwa [Enumeration1223.early_labels]))
    · exact List.mem_append_right _ (List.mem_toFinset.mp (by
        rw [Enumeration1223.late_labels]
        exact Finset.mem_sdiff.mpr ⟨hp,he⟩))
  rw [← eq] at mem
  simpa only [List.mem_append,List.mem_map] using mem

theorem obstruction (a : ℕ → ℕ)
    (fixed : ∀ q ∈ earlyRows, a q.1 % q.1 = q.2) :
    ¬ ∀ n ∈ Finset.Icc 1 5262, ∃ p ∈ Nat.primesLE 1223, n ≡ a p [MOD p] := by
  have bounded : sites.all (fun v => decide (1 ≤ v.1 ∧ v.1 ≤ 5262)) = true := by decide +kernel
  have free : sites.all (fun v => earlyRows.all (fun q => decide (v.1 % q.1 ≠ q.2))) = true := by
    decide +kernel
  intro cover
  have select (v : ℕ × ℕ) (hv : v ∈ sites) :
      ∃ q ∈ tailRows, v.1 % q.1 = a q.1 % q.1 := by
    obtain ⟨p,hp,hit⟩ := cover v.1 (Finset.mem_Icc.mpr
      (of_decide_eq_true (List.all_eq_true.mp bounded v hv)))
    rcases label_split p hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · have clear := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp free v hv) q hq)
      have eq : v.1 % q.1 = a q.1 % q.1 := hit
      exact False.elim (clear (eq.trans (fixed q hq)))
    · exact ⟨q,hq,hit⟩
  have lower := covered_weight sites tailRows a select
  have upper := capacity sites tailRows a (fun q hq v _ => by
    obtain ⟨pos,size,cap⟩ := of_decide_eq_true (List.all_eq_true.mp capacities q hq)
    exact CapaciteTrie687.row_bound 11 q.1 q.2 sites pos size cap v)
  have gap : total tailRows < total sites := by decide +kernel
  exact gap.not_ge (lower.trans upper)

end PoidsExtension131
#print axioms PoidsExtension131.obstruction
