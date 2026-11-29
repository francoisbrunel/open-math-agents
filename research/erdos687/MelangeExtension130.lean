import Partition5247

namespace MelangeExtension130
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def earlyRows : List (ℕ × ℕ) := Partition5247.early ++ [(619,554),(631,346),(641,126),(643,577),(647,201),(653,494),(659,582),(661,430),(673,387),(677,370),(683,651),(691,583),(701,286),(709,385),(719,672),(727,143),(733,47)]
def masses : List (ℕ × List (ℕ × ℕ)) := [
  (739,[(598,3019),(369,4110),(268,2767),(15,30),(336,74)]),
  (743,[(442,3020),(197,1255),(312,1629),(680,4096)]),
  (751,[(647,1776),(717,534),(554,734),(73,6956)]),
  (757,[(652,144),(155,1948),(284,720),(302,7188)]),
  (761,[(494,8511),(630,700),(135,789)]),
  (769,[(112,7379),(532,30),(652,490),(614,747),(216,1354)]),
  (773,[(262,4611),(229,3638),(624,1721),(153,30)]),
  (787,[(532,779),(41,30),(215,1507),(164,4840),(182,2844)]),
  (797,[(502,4372),(601,1171),(362,4457)]),
  (809,[(589,1470),(644,8530)]),
  (811,[(759,2545),(116,4379),(704,3076)]),
  (821,[(198,628),(262,1487),(647,299),(665,907),(104,5178),(596,1501)]),
  (823,[(194,4898),(310,3302),(734,1800)]),
  (827,[(118,9272),(598,728)]),
  (829,[(456,2745),(532,5219),(512,2036)]),
  (839,[(194,5575),(584,1501),(794,2924)]),
  (853,[(532,2761),(633,7239)]),
  (857,[(456,6273),(158,3697),(417,30)]),
  (859,[(80,7681),(122,278),(254,2041)]),
  (863,[(566,10000)]),
  (877,[(118,759),(591,5975),(8,2319),(404,947)]),
  (881,[(365,665),(857,189),(297,7235),(843,1911)]),
  (883,[(652,9241),(665,759)]),
  (887,[(331,4208),(392,5792)]),
  (907,[(191,2652),(434,1856),(217,4089),(295,1403)]),
  (911,[(262,131),(197,5645),(8,2745),(764,720),(693,759)]),
  (919,[(235,262),(265,9738)]),
  (929,[(198,2651),(888,30),(751,1520),(380,5769),(434,30)]),
  (937,[(598,3485),(309,4894),(549,674),(584,947)]),
  (941,[(262,3802),(502,5660),(167,277),(195,261)]),
  (947,[(151,4387),(451,5613)]),
  (953,[(727,6334),(793,2056),(284,1610)]),
  (967,[(652,154),(789,1856),(38,7990)]),
  (971,[(859,7285),(114,2715)]),
  (977,[(198,3191),(532,1240),(242,5569)]),
  (983,[(562,30),(838,313),(235,1123),(619,30),(90,3935),(282,3866),(780,246),(147,313),(171,84),(301,30),(591,30)]),
  (991,[(495,1210),(476,8790)]),
  (997,[(112,1427),(912,2138),(129,5054),(38,1381)]),
  (1009,[(1000,993),(459,3222),(489,30),(134,5393),(230,362)]),
  (1013,[(912,5944),(183,4056)]),
  (1019,[(194,10000)]),
  (1021,[(477,10000)]),
  (1031,[(828,9018),(908,982)]),
  (1033,[(406,3589),(213,4474),(729,756),(807,1181)]),
  (1039,[(112,1225),(940,8775)]),
  (1049,[(1000,9037),(17,963)]),
  (1051,[(828,982),(405,9018)]),
  (1061,[(1009,10000)]),
  (1063,[(3,246),(620,9754)]),
  (1069,[(963,4639),(410,5361)]),
  (1087,[(651,624),(1071,9084),(848,292)]),
  (1091,[(198,3559),(406,6441)]),
  (1093,[(669,6955),(747,3045)]),
  (1097,[(442,7010),(1,2990)]),
  (1103,[(1002,30),(445,1417),(1093,4465),(42,3944),(342,144)]),
  (1109,[(1081,1487),(752,8513)]),
  (1117,[(9,4979),(339,1012),(915,4009)]),
  (1123,[(693,2844),(770,7156)]),
  (1129,[(838,9718),(441,282)]),
  (1151,[(529,2176),(955,7824)]),
  (1153,[(603,5330),(74,4670)]),
  (1163,[(882,10000)]),
  (1171,[(598,2797),(399,7203)]),
  (1181,[(888,10000)]),
  (1187,[(415,10000)]),
  (1193,[(882,30),(1002,4856),(25,3564),(823,1520),(691,30)]),
  (1201,[(1066,8822),(56,292),(146,886)]),
  (1213,[(562,10000)]),
  (1217,[(456,1012),(1,1133),(331,7855)]),
  (1223,[(427,2652),(523,30),(733,2270),(140,5048)])]
def amount (n : ℕ) : ℕ := (masses.map (fun row =>
  ((row.2.filter fun c => c.1 == n % row.1).map Prod.snd).sum)).sum
def good (n : ℕ) := earlyRows.any (Partition5247.hits n) || decide (10028 ≤ amount n)

private def Slice (lo hi : ℕ) := ∀ n, lo ≤ n → n < hi → good n = true
private theorem leaf {lo len : ℕ} (h : (List.range' lo len).all good = true) :
    Slice lo (lo+len) := fun n low high =>
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨low,high⟩)
private theorem join {a b c : ℕ} (l : Slice a b) (r : Slice b c) : Slice a c := by
  intro n low high
  by_cases h : n < b
  · exact l n low h
  · exact r n (by omega) high

private theorem s1 : Slice 1 65 := leaf (len := 64) (by decide +kernel)
private theorem s65 : Slice 65 129 := leaf (len := 64) (by decide +kernel)
private theorem s129 : Slice 129 193 := leaf (len := 64) (by decide +kernel)
private theorem s193 : Slice 193 257 := leaf (len := 64) (by decide +kernel)
private theorem s257 : Slice 257 321 := leaf (len := 64) (by decide +kernel)
private theorem s321 : Slice 321 385 := leaf (len := 64) (by decide +kernel)
private theorem s385 : Slice 385 449 := leaf (len := 64) (by decide +kernel)
private theorem s449 : Slice 449 513 := leaf (len := 64) (by decide +kernel)
private theorem s513 : Slice 513 577 := leaf (len := 64) (by decide +kernel)
private theorem s577 : Slice 577 641 := leaf (len := 64) (by decide +kernel)
private theorem s641 : Slice 641 705 := leaf (len := 64) (by decide +kernel)
private theorem s705 : Slice 705 769 := leaf (len := 64) (by decide +kernel)
private theorem s769 : Slice 769 833 := leaf (len := 64) (by decide +kernel)
private theorem s833 : Slice 833 897 := leaf (len := 64) (by decide +kernel)
private theorem s897 : Slice 897 961 := leaf (len := 64) (by decide +kernel)
private theorem s961 : Slice 961 1025 := leaf (len := 64) (by decide +kernel)
private theorem s1025 : Slice 1025 1089 := leaf (len := 64) (by decide +kernel)
private theorem s1089 : Slice 1089 1153 := leaf (len := 64) (by decide +kernel)
private theorem s1153 : Slice 1153 1217 := leaf (len := 64) (by decide +kernel)
private theorem s1217 : Slice 1217 1281 := leaf (len := 64) (by decide +kernel)
private theorem s1281 : Slice 1281 1345 := leaf (len := 64) (by decide +kernel)
private theorem s1345 : Slice 1345 1409 := leaf (len := 64) (by decide +kernel)
private theorem s1409 : Slice 1409 1473 := leaf (len := 64) (by decide +kernel)
private theorem s1473 : Slice 1473 1537 := leaf (len := 64) (by decide +kernel)
private theorem s1537 : Slice 1537 1601 := leaf (len := 64) (by decide +kernel)
private theorem s1601 : Slice 1601 1665 := leaf (len := 64) (by decide +kernel)
private theorem s1665 : Slice 1665 1729 := leaf (len := 64) (by decide +kernel)
private theorem s1729 : Slice 1729 1793 := leaf (len := 64) (by decide +kernel)
private theorem s1793 : Slice 1793 1857 := leaf (len := 64) (by decide +kernel)
private theorem s1857 : Slice 1857 1921 := leaf (len := 64) (by decide +kernel)
private theorem s1921 : Slice 1921 1985 := leaf (len := 64) (by decide +kernel)
private theorem s1985 : Slice 1985 2049 := leaf (len := 64) (by decide +kernel)
private theorem s2049 : Slice 2049 2113 := leaf (len := 64) (by decide +kernel)
private theorem s2113 : Slice 2113 2177 := leaf (len := 64) (by decide +kernel)
private theorem s2177 : Slice 2177 2241 := leaf (len := 64) (by decide +kernel)
private theorem s2241 : Slice 2241 2305 := leaf (len := 64) (by decide +kernel)
private theorem s2305 : Slice 2305 2369 := leaf (len := 64) (by decide +kernel)
private theorem s2369 : Slice 2369 2433 := leaf (len := 64) (by decide +kernel)
private theorem s2433 : Slice 2433 2497 := leaf (len := 64) (by decide +kernel)
private theorem s2497 : Slice 2497 2561 := leaf (len := 64) (by decide +kernel)
private theorem s2561 : Slice 2561 2625 := leaf (len := 64) (by decide +kernel)
private theorem s2625 : Slice 2625 2689 := leaf (len := 64) (by decide +kernel)
private theorem s2689 : Slice 2689 2753 := leaf (len := 64) (by decide +kernel)
private theorem s2753 : Slice 2753 2817 := leaf (len := 64) (by decide +kernel)
private theorem s2817 : Slice 2817 2881 := leaf (len := 64) (by decide +kernel)
private theorem s2881 : Slice 2881 2945 := leaf (len := 64) (by decide +kernel)
private theorem s2945 : Slice 2945 3009 := leaf (len := 64) (by decide +kernel)
private theorem s3009 : Slice 3009 3073 := leaf (len := 64) (by decide +kernel)
private theorem s3073 : Slice 3073 3137 := leaf (len := 64) (by decide +kernel)
private theorem s3137 : Slice 3137 3201 := leaf (len := 64) (by decide +kernel)
private theorem s3201 : Slice 3201 3265 := leaf (len := 64) (by decide +kernel)
private theorem s3265 : Slice 3265 3329 := leaf (len := 64) (by decide +kernel)
private theorem s3329 : Slice 3329 3393 := leaf (len := 64) (by decide +kernel)
private theorem s3393 : Slice 3393 3457 := leaf (len := 64) (by decide +kernel)
private theorem s3457 : Slice 3457 3521 := leaf (len := 64) (by decide +kernel)
private theorem s3521 : Slice 3521 3585 := leaf (len := 64) (by decide +kernel)
private theorem s3585 : Slice 3585 3649 := leaf (len := 64) (by decide +kernel)
private theorem s3649 : Slice 3649 3713 := leaf (len := 64) (by decide +kernel)
private theorem s3713 : Slice 3713 3777 := leaf (len := 64) (by decide +kernel)
private theorem s3777 : Slice 3777 3841 := leaf (len := 64) (by decide +kernel)
private theorem s3841 : Slice 3841 3905 := leaf (len := 64) (by decide +kernel)
private theorem s3905 : Slice 3905 3969 := leaf (len := 64) (by decide +kernel)
private theorem s3969 : Slice 3969 4033 := leaf (len := 64) (by decide +kernel)
private theorem s4033 : Slice 4033 4097 := leaf (len := 64) (by decide +kernel)
private theorem s4097 : Slice 4097 4161 := leaf (len := 64) (by decide +kernel)
private theorem s4161 : Slice 4161 4225 := leaf (len := 64) (by decide +kernel)
private theorem s4225 : Slice 4225 4289 := leaf (len := 64) (by decide +kernel)
private theorem s4289 : Slice 4289 4353 := leaf (len := 64) (by decide +kernel)
private theorem s4353 : Slice 4353 4417 := leaf (len := 64) (by decide +kernel)
private theorem s4417 : Slice 4417 4481 := leaf (len := 64) (by decide +kernel)
private theorem s4481 : Slice 4481 4545 := leaf (len := 64) (by decide +kernel)
private theorem s4545 : Slice 4545 4609 := leaf (len := 64) (by decide +kernel)
private theorem s4609 : Slice 4609 4673 := leaf (len := 64) (by decide +kernel)
private theorem s4673 : Slice 4673 4737 := leaf (len := 64) (by decide +kernel)
private theorem s4737 : Slice 4737 4801 := leaf (len := 64) (by decide +kernel)
private theorem s4801 : Slice 4801 4865 := leaf (len := 64) (by decide +kernel)
private theorem s4865 : Slice 4865 4929 := leaf (len := 64) (by decide +kernel)
private theorem s4929 : Slice 4929 4993 := leaf (len := 64) (by decide +kernel)
private theorem s4993 : Slice 4993 5057 := leaf (len := 64) (by decide +kernel)
private theorem s5057 : Slice 5057 5121 := leaf (len := 64) (by decide +kernel)
private theorem s5121 : Slice 5121 5185 := leaf (len := 64) (by decide +kernel)
private theorem s5185 : Slice 5185 5249 := leaf (len := 64) (by decide +kernel)
private theorem s5249 : Slice 5249 5263 := leaf (len := 14) (by decide +kernel)
private theorem interval : Slice 1 5263 := (join (join (join (join (join (join s1 s65) (join s129 (join s193 s257))) (join (join s321 s385) (join s449 (join s513 s577)))) (join (join (join s641 s705) (join s769 (join s833 s897))) (join (join s961 s1025) (join s1089 (join s1153 s1217))))) (join (join (join (join s1281 s1345) (join s1409 (join s1473 s1537))) (join (join s1601 s1665) (join s1729 (join s1793 s1857)))) (join (join (join s1921 s1985) (join s2049 (join s2113 s2177))) (join (join s2241 (join s2305 s2369)) (join s2433 (join s2497 s2561)))))) (join (join (join (join (join s2625 s2689) (join s2753 (join s2817 s2881))) (join (join s2945 s3009) (join s3073 (join s3137 s3201)))) (join (join (join s3265 s3329) (join s3393 (join s3457 s3521))) (join (join s3585 (join s3649 s3713)) (join s3777 (join s3841 s3905))))) (join (join (join (join s3969 s4033) (join s4097 (join s4161 s4225))) (join (join s4289 s4353) (join s4417 (join s4481 s4545)))) (join (join (join s4609 s4673) (join s4737 (join s4801 s4865))) (join (join s4929 (join s4993 s5057)) (join s5121 (join s5185 s5249)))))))

theorem labels : earlyRows.map Prod.fst ++ masses.map Prod.fst =
    Enumeration1223.early ++ Enumeration1223.late := by decide +kernel

theorem row_masses : ∀ row ∈ masses, (row.2.map Prod.snd).sum = 10000 := by
  have h : masses.all (fun row => (row.2.map Prod.snd).sum == 10000) = true := by decide +kernel
  exact fun row hr => eq_of_beq (List.all_eq_true.mp h row hr)

theorem fractional_cover (n : ℕ) (hn : n ∈ Icc 1 5262)
    (free : earlyRows.any (Partition5247.hits n) = false) : 10028 ≤ amount n := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have h := interval n lo (by omega)
  simpa [good,free] using h

end MelangeExtension130
#print axioms MelangeExtension130.labels
#print axioms MelangeExtension130.row_masses
#print axioms MelangeExtension130.fractional_cover
