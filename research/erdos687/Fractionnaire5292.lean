import Partition5247

namespace Fractionnaire5292
open Finset
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def den : ℕ := 83462742868
def tables : List (ℕ × List (ℕ × ℕ)) := [
  (619,[(442,3414299476),(381,22630935745),(310,17780232325),(554,39637275322)]),
  (631,[(346,83462742868)]),
  (641,[(532,10832719947),(457,67843427546),(424,4786595375)]),
  (643,[(262,44849134302),(577,38613608566)]),
  (647,[(571,5362545227),(114,17780232325),(201,60319965316)]),
  (653,[(456,27387033908),(494,33536408180),(273,4786595375),(289,17752705405)]),
  (659,[(582,69144512697),(93,4364258896),(635,9953971275)]),
  (661,[(430,83462742868)]),
  (673,[(198,9877415784),(387,73585327084)]),
  (677,[(370,83462742868)]),
  (683,[(598,29875001222),(21,12458541913),(651,41129199733)]),
  (691,[(356,52224112224),(85,31238630644)]),
  (701,[(286,65497137803),(407,13765220096),(654,4200384969)]),
  (709,[(456,7294656105),(291,21232792990),(152,2711181549),(186,52224112224)]),
  (719,[(672,83462742868)]),
  (727,[(562,7497776924),(652,11355377206),(519,2511021585),(32,47803287176),(284,14295279977)]),
  (733,[(47,83462742868)]),
  (739,[(582,2711181549),(268,72426902102),(336,8324659217)]),
  (743,[(442,78419841655),(680,5042901213)]),
  (751,[(717,21318414119),(554,13579847356),(73,36747849557),(685,11816631836)]),
  (757,[(699,6855448834),(302,24383181810),(385,52224112224)]),
  (761,[(286,150588169),(294,7347188755),(494,75964965944)]),
  (769,[(112,83462742868)]),
  (773,[(262,5042901213),(139,34443879899),(229,1754400299),(560,11003879653),(153,31217681804)]),
  (787,[(532,30203889021),(83,5362545227),(215,3190732360),(669,43825467546),(182,880108714)]),
  (797,[(115,34971718518),(601,15619315322),(701,2303731780),(362,10572349613),(81,19995627635)]),
  (809,[(198,20215361349),(644,63247381519)]),
  (811,[(116,16943350667),(548,19804498890),(704,46714893311)]),
  (821,[(406,4781671464),(49,78100197641),(104,580873763)]),
  (823,[(310,37747616468),(258,19520427520),(294,26194698880)]),
  (827,[(118,83462742868)]),
  (829,[(456,20783663641),(214,12699994292),(242,14318230171),(512,35660854764)]),
  (839,[(828,9877415784),(194,53369965735),(584,20215361349)]),
  (853,[(532,40784367417),(633,35659455692),(174,7018919759)]),
  (857,[(262,32218477591),(456,27997389214),(502,23246876063)]),
  (859,[(582,8549006690),(80,58418107456),(122,1550045863),(254,14945582859)]),
  (863,[(545,12191105401),(114,40033006823),(566,31238630644)]),
  (877,[(652,9877415784),(803,12151154565),(8,19327859403),(398,13593353097),(385,17780232325),(475,10732727694)]),
  (881,[(406,36665746977),(297,11035840766),(843,35761155125)]),
  (883,[(652,62229949878),(26,21232792990)]),
  (887,[(332,20215361349),(392,63247381519)]),
  (907,[(501,42816753922),(591,23218122855),(434,880108714),(217,16547757377)]),
  (911,[(262,1352229762),(286,8783706322),(197,66914985491),(215,6411821293)]),
  (919,[(235,52224112224),(265,31238630644)]),
  (929,[(888,31238630644),(434,52224112224)]),
  (937,[(309,20707101270),(879,31517010954),(584,31238630644)]),
  (941,[(502,60215866805),(527,23246876063)]),
  (947,[(151,15619315322),(451,67843427546)]),
  (953,[(126,18632814119),(107,8683164256),(727,45462528854),(284,10684235639)]),
  (967,[(38,68517160009),(37,14945582859)]),
  (971,[(437,3064767691),(859,52224112224),(417,28173862953)]),
  (977,[(198,38630759127),(532,1641766483),(188,23142777552),(284,20047439706)]),
  (983,[(582,3058041932),(838,32148828461),(940,7609883529),(273,40645988946)]),
  (991,[(74,65682510543),(476,17780232325)]),
  (997,[(129,10531529374),(801,25044635412),(38,47886578082)]),
  (1009,[(1000,7609883529),(459,38897452686),(489,5716776009),(134,31238630644)]),
  (1013,[(912,8199586052),(733,10454967003),(44,49635729677),(140,15172460136)]),
  (1019,[(529,4786595375),(194,78676147493)]),
  (1021,[(477,52224112224),(187,31238630644)]),
  (1031,[(828,73585327084),(77,2782537281),(925,7094878503)]),
  (1033,[(406,23218122855),(213,60244620013)]),
  (1039,[(940,75852859339),(369,7609883529)]),
  (1049,[(1000,31989130604),(992,17965605065),(45,33508007199)]),
  (1051,[(598,39822521550),(838,10858394830),(405,32781826488)]),
  (1061,[(126,64829928749),(442,1628601737),(1009,17004212382)]),
  (1063,[(620,52224112224),(980,31238630644)]),
  (1069,[(723,4812442231),(410,78650300637)]),
  (1087,[(1071,52224112224),(482,31238630644)]),
  (1091,[(198,14739206608),(406,18797201572),(709,49926334688)]),
  (1093,[(286,9031310574),(669,36747849557),(747,35576164786),(920,2107417951)]),
  (1097,[(912,5847558399),(775,17392782841),(859,28047898284),(902,32174503344)]),
  (1103,[(1093,83462742868)]),
  (1109,[(109,10684235639),(1081,72778507229)]),
  (1117,[(9,66519392201),(915,16943350667)]),
  (1123,[(669,17780232325),(770,65682510543)]),
  (1129,[(838,40455519577),(441,11054038547),(680,31953184744)]),
  (1151,[(529,17489627314),(955,10684235639),(668,55288879915)]),
  (1153,[(603,82582634154),(74,880108714)]),
  (1163,[(882,83462742868)]),
  (1171,[(598,13765220096),(399,69697522772)]),
  (1181,[(888,52224112224),(649,31238630644)]),
  (1187,[(415,83462742868)]),
  (1193,[(1002,78517610209),(487,4945132659)]),
  (1201,[(1066,83462742868)]),
  (1213,[(562,75964965944),(1060,1194251528),(627,6303525396)]),
  (1217,[(1,67415962002),(331,16046780866)]),
  (1223,[(140,83462742868)])]

def hitMass (n : ℕ) : ℕ := (tables.map (fun row =>
  ((row.2.filter fun c => c.1 == n % row.1).map Prod.snd).sum)).sum

def good (n : ℕ) := Partition5247.early.any (Partition5247.hits n) || decide (den ≤ hitMass n)

private def Slice (lo hi : ℕ) := ∀ n, lo ≤ n → n < hi → good n = true

private theorem leaf {lo len : ℕ} (h : (List.range' lo len).all good = true) :
    Slice lo (lo+len) := fun n low high =>
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨low,high⟩)

private theorem join {a b c : ℕ} (l : Slice a b) (r : Slice b c) : Slice a c := by
  intro n low high
  by_cases h : n < b
  · exact l n low h
  · exact r n (by omega) high

private theorem s1 : Slice 1 49 := leaf (len := 48) (by decide +kernel)
private theorem s49 : Slice 49 97 := leaf (len := 48) (by decide +kernel)
private theorem s97 : Slice 97 145 := leaf (len := 48) (by decide +kernel)
private theorem s145 : Slice 145 193 := leaf (len := 48) (by decide +kernel)
private theorem s193 : Slice 193 241 := leaf (len := 48) (by decide +kernel)
private theorem s241 : Slice 241 289 := leaf (len := 48) (by decide +kernel)
private theorem s289 : Slice 289 337 := leaf (len := 48) (by decide +kernel)
private theorem s337 : Slice 337 385 := leaf (len := 48) (by decide +kernel)
private theorem s385 : Slice 385 433 := leaf (len := 48) (by decide +kernel)
private theorem s433 : Slice 433 481 := leaf (len := 48) (by decide +kernel)
private theorem s481 : Slice 481 529 := leaf (len := 48) (by decide +kernel)
private theorem s529 : Slice 529 577 := leaf (len := 48) (by decide +kernel)
private theorem s577 : Slice 577 625 := leaf (len := 48) (by decide +kernel)
private theorem s625 : Slice 625 673 := leaf (len := 48) (by decide +kernel)
private theorem s673 : Slice 673 721 := leaf (len := 48) (by decide +kernel)
private theorem s721 : Slice 721 769 := leaf (len := 48) (by decide +kernel)
private theorem s769 : Slice 769 817 := leaf (len := 48) (by decide +kernel)
private theorem s817 : Slice 817 865 := leaf (len := 48) (by decide +kernel)
private theorem s865 : Slice 865 913 := leaf (len := 48) (by decide +kernel)
private theorem s913 : Slice 913 961 := leaf (len := 48) (by decide +kernel)
private theorem s961 : Slice 961 1009 := leaf (len := 48) (by decide +kernel)
private theorem s1009 : Slice 1009 1057 := leaf (len := 48) (by decide +kernel)
private theorem s1057 : Slice 1057 1105 := leaf (len := 48) (by decide +kernel)
private theorem s1105 : Slice 1105 1153 := leaf (len := 48) (by decide +kernel)
private theorem s1153 : Slice 1153 1201 := leaf (len := 48) (by decide +kernel)
private theorem s1201 : Slice 1201 1249 := leaf (len := 48) (by decide +kernel)
private theorem s1249 : Slice 1249 1297 := leaf (len := 48) (by decide +kernel)
private theorem s1297 : Slice 1297 1345 := leaf (len := 48) (by decide +kernel)
private theorem s1345 : Slice 1345 1393 := leaf (len := 48) (by decide +kernel)
private theorem s1393 : Slice 1393 1441 := leaf (len := 48) (by decide +kernel)
private theorem s1441 : Slice 1441 1489 := leaf (len := 48) (by decide +kernel)
private theorem s1489 : Slice 1489 1537 := leaf (len := 48) (by decide +kernel)
private theorem s1537 : Slice 1537 1585 := leaf (len := 48) (by decide +kernel)
private theorem s1585 : Slice 1585 1633 := leaf (len := 48) (by decide +kernel)
private theorem s1633 : Slice 1633 1681 := leaf (len := 48) (by decide +kernel)
private theorem s1681 : Slice 1681 1729 := leaf (len := 48) (by decide +kernel)
private theorem s1729 : Slice 1729 1777 := leaf (len := 48) (by decide +kernel)
private theorem s1777 : Slice 1777 1825 := leaf (len := 48) (by decide +kernel)
private theorem s1825 : Slice 1825 1873 := leaf (len := 48) (by decide +kernel)
private theorem s1873 : Slice 1873 1921 := leaf (len := 48) (by decide +kernel)
private theorem s1921 : Slice 1921 1969 := leaf (len := 48) (by decide +kernel)
private theorem s1969 : Slice 1969 2017 := leaf (len := 48) (by decide +kernel)
private theorem s2017 : Slice 2017 2065 := leaf (len := 48) (by decide +kernel)
private theorem s2065 : Slice 2065 2113 := leaf (len := 48) (by decide +kernel)
private theorem s2113 : Slice 2113 2161 := leaf (len := 48) (by decide +kernel)
private theorem s2161 : Slice 2161 2209 := leaf (len := 48) (by decide +kernel)
private theorem s2209 : Slice 2209 2257 := leaf (len := 48) (by decide +kernel)
private theorem s2257 : Slice 2257 2305 := leaf (len := 48) (by decide +kernel)
private theorem s2305 : Slice 2305 2353 := leaf (len := 48) (by decide +kernel)
private theorem s2353 : Slice 2353 2401 := leaf (len := 48) (by decide +kernel)
private theorem s2401 : Slice 2401 2449 := leaf (len := 48) (by decide +kernel)
private theorem s2449 : Slice 2449 2497 := leaf (len := 48) (by decide +kernel)
private theorem s2497 : Slice 2497 2545 := leaf (len := 48) (by decide +kernel)
private theorem s2545 : Slice 2545 2593 := leaf (len := 48) (by decide +kernel)
private theorem s2593 : Slice 2593 2641 := leaf (len := 48) (by decide +kernel)
private theorem s2641 : Slice 2641 2689 := leaf (len := 48) (by decide +kernel)
private theorem s2689 : Slice 2689 2737 := leaf (len := 48) (by decide +kernel)
private theorem s2737 : Slice 2737 2785 := leaf (len := 48) (by decide +kernel)
private theorem s2785 : Slice 2785 2833 := leaf (len := 48) (by decide +kernel)
private theorem s2833 : Slice 2833 2881 := leaf (len := 48) (by decide +kernel)
private theorem s2881 : Slice 2881 2929 := leaf (len := 48) (by decide +kernel)
private theorem s2929 : Slice 2929 2977 := leaf (len := 48) (by decide +kernel)
private theorem s2977 : Slice 2977 3025 := leaf (len := 48) (by decide +kernel)
private theorem s3025 : Slice 3025 3073 := leaf (len := 48) (by decide +kernel)
private theorem s3073 : Slice 3073 3121 := leaf (len := 48) (by decide +kernel)
private theorem s3121 : Slice 3121 3169 := leaf (len := 48) (by decide +kernel)
private theorem s3169 : Slice 3169 3217 := leaf (len := 48) (by decide +kernel)
private theorem s3217 : Slice 3217 3265 := leaf (len := 48) (by decide +kernel)
private theorem s3265 : Slice 3265 3313 := leaf (len := 48) (by decide +kernel)
private theorem s3313 : Slice 3313 3361 := leaf (len := 48) (by decide +kernel)
private theorem s3361 : Slice 3361 3409 := leaf (len := 48) (by decide +kernel)
private theorem s3409 : Slice 3409 3457 := leaf (len := 48) (by decide +kernel)
private theorem s3457 : Slice 3457 3505 := leaf (len := 48) (by decide +kernel)
private theorem s3505 : Slice 3505 3553 := leaf (len := 48) (by decide +kernel)
private theorem s3553 : Slice 3553 3601 := leaf (len := 48) (by decide +kernel)
private theorem s3601 : Slice 3601 3649 := leaf (len := 48) (by decide +kernel)
private theorem s3649 : Slice 3649 3697 := leaf (len := 48) (by decide +kernel)
private theorem s3697 : Slice 3697 3745 := leaf (len := 48) (by decide +kernel)
private theorem s3745 : Slice 3745 3793 := leaf (len := 48) (by decide +kernel)
private theorem s3793 : Slice 3793 3841 := leaf (len := 48) (by decide +kernel)
private theorem s3841 : Slice 3841 3889 := leaf (len := 48) (by decide +kernel)
private theorem s3889 : Slice 3889 3937 := leaf (len := 48) (by decide +kernel)
private theorem s3937 : Slice 3937 3985 := leaf (len := 48) (by decide +kernel)
private theorem s3985 : Slice 3985 4033 := leaf (len := 48) (by decide +kernel)
private theorem s4033 : Slice 4033 4081 := leaf (len := 48) (by decide +kernel)
private theorem s4081 : Slice 4081 4129 := leaf (len := 48) (by decide +kernel)
private theorem s4129 : Slice 4129 4177 := leaf (len := 48) (by decide +kernel)
private theorem s4177 : Slice 4177 4225 := leaf (len := 48) (by decide +kernel)
private theorem s4225 : Slice 4225 4273 := leaf (len := 48) (by decide +kernel)
private theorem s4273 : Slice 4273 4321 := leaf (len := 48) (by decide +kernel)
private theorem s4321 : Slice 4321 4369 := leaf (len := 48) (by decide +kernel)
private theorem s4369 : Slice 4369 4417 := leaf (len := 48) (by decide +kernel)
private theorem s4417 : Slice 4417 4465 := leaf (len := 48) (by decide +kernel)
private theorem s4465 : Slice 4465 4513 := leaf (len := 48) (by decide +kernel)
private theorem s4513 : Slice 4513 4561 := leaf (len := 48) (by decide +kernel)
private theorem s4561 : Slice 4561 4609 := leaf (len := 48) (by decide +kernel)
private theorem s4609 : Slice 4609 4657 := leaf (len := 48) (by decide +kernel)
private theorem s4657 : Slice 4657 4705 := leaf (len := 48) (by decide +kernel)
private theorem s4705 : Slice 4705 4753 := leaf (len := 48) (by decide +kernel)
private theorem s4753 : Slice 4753 4801 := leaf (len := 48) (by decide +kernel)
private theorem s4801 : Slice 4801 4849 := leaf (len := 48) (by decide +kernel)
private theorem s4849 : Slice 4849 4897 := leaf (len := 48) (by decide +kernel)
private theorem s4897 : Slice 4897 4945 := leaf (len := 48) (by decide +kernel)
private theorem s4945 : Slice 4945 4993 := leaf (len := 48) (by decide +kernel)
private theorem s4993 : Slice 4993 5041 := leaf (len := 48) (by decide +kernel)
private theorem s5041 : Slice 5041 5089 := leaf (len := 48) (by decide +kernel)
private theorem s5089 : Slice 5089 5137 := leaf (len := 48) (by decide +kernel)
private theorem s5137 : Slice 5137 5185 := leaf (len := 48) (by decide +kernel)
private theorem s5185 : Slice 5185 5233 := leaf (len := 48) (by decide +kernel)
private theorem s5233 : Slice 5233 5281 := leaf (len := 48) (by decide +kernel)
private theorem s5281 : Slice 5281 5293 := leaf (len := 12) (by decide +kernel)

private theorem interval : Slice 1 5293 := (join (join (join (join (join (join (join s1 s49) (join s97 s145)) (join (join s193 s241) (join s289 s337))) (join (join (join s385 s433) (join s481 s529)) (join (join s577 s625) (join s673 s721)))) (join (join (join (join s769 s817) (join s865 s913)) (join (join s961 s1009) (join s1057 s1105))) (join (join (join s1153 s1201) (join s1249 s1297)) (join (join s1345 s1393) (join s1441 s1489))))) (join (join (join (join (join s1537 s1585) (join s1633 s1681)) (join (join s1729 s1777) (join s1825 s1873))) (join (join (join s1921 s1969) (join s2017 s2065)) (join (join s2113 s2161) (join s2209 s2257)))) (join (join (join (join s2305 s2353) (join s2401 s2449)) (join (join s2497 s2545) (join s2593 s2641))) (join (join (join s2689 s2737) (join s2785 s2833)) (join (join s2881 s2929) (join s2977 s3025)))))) (join (join (join (join (join (join s3073 s3121) (join s3169 s3217)) (join (join s3265 s3313) (join s3361 s3409))) (join (join (join s3457 s3505) (join s3553 s3601)) (join (join s3649 s3697) (join s3745 s3793)))) (join (join (join (join s3841 s3889) (join s3937 s3985)) (join (join s4033 s4081) (join s4129 s4177))) (join (join (join s4225 s4273) (join s4321 s4369)) (join (join s4417 s4465) (join s4513 s4561))))) (join (join (join (join s4609 s4657) (join s4705 s4753)) (join (join s4801 s4849) (join s4897 s4945))) (join (join (join s4993 s5041) (join s5089 s5137)) (join (join s5185 s5233) s5281)))))

theorem prime_rows : tables.map Prod.fst = Enumeration1223.late := by decide +kernel

theorem row_masses : ∀ row ∈ tables, (row.2.map Prod.snd).sum = den := by
  have ok : tables.all (fun row => (row.2.map Prod.snd).sum == den) = true := by decide +kernel
  exact fun row h => eq_of_beq (List.all_eq_true.mp ok row h)

theorem fractional_cover (n : ℕ) (hn : n ∈ Icc 1 5292)
    (free : Partition5247.early.any (Partition5247.hits n) = false) : den ≤ hitMass n := by
  obtain ⟨low,high⟩ := mem_Icc.mp hn
  have h := interval n low (by omega)
  simpa [good,free] using h

end Fractionnaire5292
#print axioms Fractionnaire5292.prime_rows
#print axioms Fractionnaire5292.row_masses
#print axioms Fractionnaire5292.fractional_cover
