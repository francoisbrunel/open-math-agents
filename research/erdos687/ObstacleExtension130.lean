import ArbreExtension687

namespace ObstacleExtension130

open ChargePonderee687 ArbreExtension687

set_option maxRecDepth 65536

set_option maxHeartbeats 16000000

private def d0 : Domain := fun _ _ => true

private def d0a := restrict d0 769 112 true

private def d0aa := restrict d0a 827 118 true

private def d0aaa := restrict d0aa 823 310 true

private def w0aaa : Table := [(198,2264),(262,8177),(406,7130),(442,5773),(456,9869),(502,8177),(532,7368),(562,5088),
   (598,8951),(652,6831),(828,5480),(838,4629),(882,3988),(888,2556),(912,4189),(940,4163),
   (1000,7634),(1002,3988),(1066,2537),(1098,10000),(1108,7991),(1218,10000),(1246,5362),(1398,8955),
   (1456,3385),(1468,6687),(1486,5362),(1548,10000),(1570,6427),(1602,10000),(1680,2556),(1738,5733),
   (1746,5112),(1756,9169),(1762,5226),(1798,6450),(1816,9886),(1830,5199),(1840,9075),(1872,6335),
   (1972,7845),(2016,2556),(2032,6529),(2056,10000),(2070,5112),(2106,6545),(2152,10000),(2158,7045),
   (2166,4140),(2170,6467),(2190,7301),(2196,2340),(2232,10000),(2238,7301),(2248,10000),(2262,8112),
   (2292,2632),(2326,8413),(2380,10000),(2418,4332),(2458,9254),(2472,6411),(2548,10000),(2586,5480),
   (2746,10000),(2890,7575),(2938,6179),(2940,4896),(2970,8535),(2988,7977),(2992,2364),(3016,3195),
   (3018,5837),(3022,7929),(3096,10000),(3120,10000),(3192,9307),(3208,6012),(3222,7779),(3250,10000),
   (3292,3409),(3312,8179),(3330,4743),(3360,10000),(3388,6227),(3468,8788),(3486,6784),(3516,9241),
   (3538,10000),(3540,10000),(3550,10000),(3558,6615),(3586,10000),(3652,7444),(3690,3142),(3772,4801),
   (3828,8202),(3880,4038),(3906,4466),(3912,7421),(3940,8224),(3948,7321),(3976,7444),(3982,7444),
   (4018,7577),(4026,3471),(4062,831),(4096,5255),(4150,9924),(4170,3471),(4192,4888),(4266,3471),
   (4270,10000),(4332,6109),(4402,7660),(4408,3455),(4440,4897),(4702,8359),(4752,4652),(4770,5134),
   (4830,7636),(4860,2071),(4872,1844),(4900,5811),(5032,4520),(5188,2221),(5196,2425),(5262,7522)]

private def c0aaa_0 : Table := [(739,13471),(743,11584),(751,16615),(757,14629),(761,12557)]

private theorem okc0aaa_0 : c0aaa_0.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_5 : Table := [(769,0),(773,13989),(787,13913),(797,11319),(809,12150)]

private theorem okc0aaa_5 : c0aaa_5.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_10 : Table := [(811,15734),(821,11339),(823,0),(827,0),(829,14670)]

private theorem okc0aaa_10 : c0aaa_10.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_15 : Table := [(839,16336),(853,14669),(857,16336),(859,15691),(863,10209)]

private theorem okc0aaa_15 : c0aaa_15.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_20 : Table := [(877,14467),(881,13255),(883,11164),(887,12364),(907,10831)]

private theorem okc0aaa_20 : c0aaa_20.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_25 : Table := [(911,12643),(919,10000),(929,12556),(937,15363),(941,11648)]

private theorem okc0aaa_25 : c0aaa_25.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_30 : Table := [(947,12364),(953,12556),(967,12311),(971,10000),(977,12265)]

private theorem okc0aaa_30 : c0aaa_30.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_35 : Table := [(983,10000),(991,14151),(997,10000),(1009,13471),(1013,10368)]

private theorem okc0aaa_35 : c0aaa_35.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_40 : Table := [(1019,20000),(1021,10000),(1031,13055),(1033,13541),(1039,10000)]

private theorem okc0aaa_40 : c0aaa_40.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_45 : Table := [(1049,10059),(1051,10000),(1061,10000),(1063,11844),(1069,10000)]

private theorem okc0aaa_45 : c0aaa_45.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_50 : Table := [(1087,13154),(1091,12264),(1093,12547),(1097,13409),(1103,10000)]

private theorem okc0aaa_50 : c0aaa_50.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_55 : Table := [(1109,10756),(1117,10000),(1123,10717),(1129,14629),(1151,10000)]

private theorem okc0aaa_55 : c0aaa_55.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_60 : Table := [(1153,10000),(1163,10000),(1171,13848),(1181,12556),(1187,17444)]

private theorem okc0aaa_60 : c0aaa_60.all (fits d0aaa w0aaa) = true := by decide +kernel

private def c0aaa_65 : Table := [(1193,10216),(1201,11325),(1213,13065),(1217,17444),(1223,10000)]

private theorem okc0aaa_65 : c0aaa_65.all (fits d0aaa w0aaa) = true := by decide +kernel

private def p0aaa := c0aaa_0 ++ c0aaa_5 ++ c0aaa_10 ++ c0aaa_15 ++ c0aaa_20 ++ c0aaa_25 ++ c0aaa_30 ++ c0aaa_35 ++ c0aaa_40 ++ c0aaa_45 ++ c0aaa_50 ++ c0aaa_55 ++ c0aaa_60 ++ c0aaa_65

private theorem t0aaa : impossible d0aaa := by
  apply leaf d0aaa w0aaa p0aaa
  · simp only [p0aaa,List.all_append,okc0aaa_0,okc0aaa_5,okc0aaa_10,okc0aaa_15,okc0aaa_20,okc0aaa_25,okc0aaa_30,okc0aaa_35,okc0aaa_40,okc0aaa_45,okc0aaa_50,okc0aaa_55,okc0aaa_60,okc0aaa_65,Bool.and_self]
  all_goals decide +kernel

private def d0aab := restrict d0aa 823 310 false

private def d0aaba := restrict d0aab 907 295 true

private def w0aaba : Table := [(198,27),(262,82),(406,56),(442,87),(456,83),(502,87),(532,63),(562,73),
   (598,82),(652,59),(828,52),(838,37),(882,100),(912,52),(940,64),(1000,83),
   (1002,39),(1066,17),(1098,92),(1108,87),(1126,5),(1218,100),(1246,44),(1398,100),
   (1456,44),(1468,77),(1486,49),(1548,100),(1570,59),(1602,100),(1680,33),(1738,52),
   (1746,51),(1756,70),(1762,40),(1798,52),(1816,70),(1830,50),(1840,81),(1872,46),
   (1956,40),(1972,89),(2016,28),(2032,81),(2056,100),(2070,73),(2106,63),(2152,96),
   (2158,55),(2166,67),(2170,52),(2190,70),(2196,40),(2232,89),(2238,74),(2248,100),
   (2262,73),(2292,27),(2326,82),(2380,92),(2418,41),(2458,72),(2472,62),(2548,96),
   (2586,48),(2746,100),(2890,83),(2938,100),(2940,51),(2970,83),(2988,51),(2992,40),
   (3018,36),(3022,72),(3096,100),(3120,100),(3192,88),(3208,61),(3222,52),(3250,100),
   (3292,32),(3312,74),(3330,57),(3360,95),(3388,61),(3468,83),(3486,35),(3516,89),
   (3538,94),(3540,100),(3550,100),(3558,60),(3586,89),(3652,72),(3690,53),(3772,50),
   (3828,78),(3880,27),(3906,33),(3912,75),(3940,73),(3948,65),(3976,50),(3982,72),
   (4018,73),(4026,24),(4062,30),(4096,53),(4150,84),(4170,23),(4192,49),(4266,19),
   (4270,100),(4332,72),(4402,60),(4408,42),(4440,60),(4686,8),(4702,84),(4752,35),
   (4770,63),(4860,28),(4872,19),(4900,52),(5032,52),(5188,30),(5196,17),(5248,100),
   (5262,83)]

private def c0aaba_0 : Table := [(739,135),(743,139),(751,160),(757,127),(761,122)]

private theorem okc0aaba_0 : c0aaba_0.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_5 : Table := [(769,0),(773,135),(787,127),(797,140),(809,100)]

private theorem okc0aaba_5 : c0aaba_5.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_10 : Table := [(811,147),(821,112),(823,117),(827,0),(829,134)]

private theorem okc0aaba_10 : c0aaba_10.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_15 : Table := [(839,146),(853,137),(857,135),(859,142),(863,100)]

private theorem okc0aaba_15 : c0aaba_15.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_20 : Table := [(877,130),(881,135),(883,100),(887,140),(907,0)]

private theorem okc0aaba_20 : c0aaba_20.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_25 : Table := [(911,122),(919,100),(929,127),(937,144),(941,106)]

private theorem okc0aaba_25 : c0aaba_25.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_30 : Table := [(947,132),(953,123),(967,123),(971,100),(977,124)]

private theorem okc0aaba_30 : c0aaba_30.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_35 : Table := [(983,100),(991,132),(997,105),(1009,119),(1013,152)]

private theorem okc0aaba_35 : c0aaba_35.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_40 : Table := [(1019,189),(1021,100),(1031,135),(1033,118),(1039,100)]

private theorem okc0aaba_40 : c0aaba_40.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_45 : Table := [(1049,100),(1051,104),(1061,122),(1063,119),(1069,104)]

private theorem okc0aaba_45 : c0aaba_45.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_50 : Table := [(1087,127),(1091,119),(1093,105),(1097,124),(1103,100)]

private theorem okc0aaba_50 : c0aaba_50.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_55 : Table := [(1109,113),(1117,100),(1123,100),(1129,137),(1151,105)]

private theorem okc0aaba_55 : c0aaba_55.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_60 : Table := [(1153,100),(1163,161),(1171,134),(1181,100),(1187,150)]

private theorem okc0aaba_60 : c0aaba_60.all (fits d0aaba w0aaba) = true := by decide +kernel

private def c0aaba_65 : Table := [(1193,100),(1201,100),(1213,124),(1217,172),(1223,100)]

private theorem okc0aaba_65 : c0aaba_65.all (fits d0aaba w0aaba) = true := by decide +kernel

private def p0aaba := c0aaba_0 ++ c0aaba_5 ++ c0aaba_10 ++ c0aaba_15 ++ c0aaba_20 ++ c0aaba_25 ++ c0aaba_30 ++ c0aaba_35 ++ c0aaba_40 ++ c0aaba_45 ++ c0aaba_50 ++ c0aaba_55 ++ c0aaba_60 ++ c0aaba_65

private theorem t0aaba : impossible d0aaba := by
  apply leaf d0aaba w0aaba p0aaba
  · simp only [p0aaba,List.all_append,okc0aaba_0,okc0aaba_5,okc0aaba_10,okc0aaba_15,okc0aaba_20,okc0aaba_25,okc0aaba_30,okc0aaba_35,okc0aaba_40,okc0aaba_45,okc0aaba_50,okc0aaba_55,okc0aaba_60,okc0aaba_65,Bool.and_self]
  all_goals decide +kernel

private def d0aabb := restrict d0aab 907 295 false

private def d0aabba := restrict d0aabb 1013 183 true

private def w0aabba : Table := [(198,40),(262,86),(406,53),(442,80),(456,91),(502,94),(532,83),(562,98),
   (598,87),(652,71),(828,58),(838,42),(882,100),(888,40),(912,74),(940,44),
   (1000,69),(1002,44),(1066,43),(1098,100),(1108,100),(1126,32),(1218,100),(1246,41),
   (1398,91),(1456,74),(1468,96),(1486,55),(1548,100),(1570,79),(1602,100),(1680,47),
   (1738,69),(1746,84),(1756,87),(1762,52),(1798,80),(1816,98),(1830,54),(1840,74),
   (1872,72),(1956,65),(1972,100),(2016,29),(2032,93),(2056,100),(2070,100),(2106,52),
   (2152,85),(2158,57),(2166,75),(2170,82),(2190,55),(2196,35),(2232,100),(2238,48),
   (2248,100),(2262,73),(2292,35),(2326,100),(2380,71),(2418,29),(2458,70),(2472,54),
   (2548,100),(2586,59),(2746,100),(2890,72),(2938,100),(2940,51),(2970,59),(2988,18),
   (2992,46),(3016,57),(3018,56),(3022,97),(3096,100),(3120,100),(3192,75),(3208,56),
   (3250,60),(3292,56),(3312,66),(3330,48),(3360,86),(3388,56),(3468,57),(3486,29),
   (3516,64),(3538,93),(3540,100),(3550,72),(3558,55),(3586,100),(3652,63),(3690,44),
   (3772,46),(3828,55),(3880,92),(3906,30),(3912,59),(3940,72),(3948,55),(3976,47),
   (3982,63),(4018,65),(4026,32),(4062,17),(4096,92),(4150,90),(4170,39),(4192,46),
   (4266,25),(4270,100),(4332,71),(4402,65),(4408,58),(4440,42),(4686,32),(4702,75),
   (4752,17),(4770,58),(4830,75),(4860,25),(4872,18),(4900,58),(5032,71),(5188,53),
   (5196,31),(5262,57)]

private def c0aabba_0 : Table := [(739,159),(743,138),(751,156),(757,146),(761,123)]

private theorem okc0aabba_0 : c0aabba_0.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_5 : Table := [(769,0),(773,144),(787,135),(797,138),(809,165)]

private theorem okc0aabba_5 : c0aabba_5.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_10 : Table := [(811,155),(821,140),(823,103),(827,0),(829,138)]

private theorem okc0aabba_10 : c0aabba_10.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_15 : Table := [(839,145),(853,131),(857,173),(859,144),(863,100)]

private theorem okc0aabba_15 : c0aabba_15.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_20 : Table := [(877,116),(881,126),(883,100),(887,147),(907,117)]

private theorem okc0aabba_20 : c0aabba_20.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_25 : Table := [(911,117),(919,122),(929,140),(937,142),(941,119)]

private theorem okc0aabba_25 : c0aabba_25.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_30 : Table := [(947,147),(953,147),(967,131),(971,100),(977,125)]

private theorem okc0aabba_30 : c0aabba_30.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_35 : Table := [(983,100),(991,112),(997,132),(1009,125),(1013,0)]

private theorem okc0aabba_35 : c0aabba_35.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_40 : Table := [(1019,200),(1021,100),(1031,130),(1033,107),(1039,100)]

private theorem okc0aabba_40 : c0aabba_40.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_45 : Table := [(1049,100),(1051,129),(1061,146),(1063,118),(1069,132)]

private theorem okc0aabba_45 : c0aabba_45.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_50 : Table := [(1087,128),(1091,111),(1093,107),(1097,156),(1103,100)]

private theorem okc0aabba_50 : c0aabba_50.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_55 : Table := [(1109,113),(1117,118),(1123,115),(1129,142),(1151,110)]

private theorem okc0aabba_55 : c0aabba_55.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_60 : Table := [(1153,104),(1163,156),(1171,138),(1181,100),(1187,147)]

private theorem okc0aabba_60 : c0aabba_60.all (fits d0aabba w0aabba) = true := by decide +kernel

private def c0aabba_65 : Table := [(1193,100),(1201,100),(1213,117),(1217,163),(1223,130)]

private theorem okc0aabba_65 : c0aabba_65.all (fits d0aabba w0aabba) = true := by decide +kernel

private def p0aabba := c0aabba_0 ++ c0aabba_5 ++ c0aabba_10 ++ c0aabba_15 ++ c0aabba_20 ++ c0aabba_25 ++ c0aabba_30 ++ c0aabba_35 ++ c0aabba_40 ++ c0aabba_45 ++ c0aabba_50 ++ c0aabba_55 ++ c0aabba_60 ++ c0aabba_65

private theorem t0aabba : impossible d0aabba := by
  apply leaf d0aabba w0aabba p0aabba
  · simp only [p0aabba,List.all_append,okc0aabba_0,okc0aabba_5,okc0aabba_10,okc0aabba_15,okc0aabba_20,okc0aabba_25,okc0aabba_30,okc0aabba_35,okc0aabba_40,okc0aabba_45,okc0aabba_50,okc0aabba_55,okc0aabba_60,okc0aabba_65,Bool.and_self]
  all_goals decide +kernel

private def d0aabbb := restrict d0aabb 1013 183 false

private def w0aabbb : Table := [(198,3880),(262,8368),(406,5962),(442,8105),(456,9006),(502,9239),(532,7002),(562,4406),
   (598,7910),(652,7391),(828,5681),(838,1080),(882,10000),(888,3880),(912,5675),(940,5698),
   (1000,6760),(1002,3688),(1066,2373),(1098,10000),(1108,7715),(1126,872),(1218,10000),(1246,4373),
   (1398,8548),(1456,6111),(1468,8145),(1486,5021),(1498,2373),(1548,10000),(1570,5857),(1602,10000),
   (1680,4326),(1738,5636),(1746,6238),(1756,9864),(1762,5840),(1798,5772),(1816,10000),(1830,5252),
   (1840,8671),(1872,8158),(1956,4824),(1972,10000),(2016,3131),(2032,8938),(2056,10000),(2070,4739),
   (2106,6685),(2152,9445),(2158,6358),(2166,6432),(2170,8531),(2190,6751),(2196,3325),(2232,9379),
   (2238,6926),(2248,10000),(2262,8315),(2292,3562),(2326,10000),(2380,9611),(2418,4537),(2458,7491),
   (2472,6463),(2548,9877),(2586,5847),(2746,10000),(2890,7049),(2938,6018),(2940,5550),(2970,7078),
   (2988,10000),(2992,4581),(3016,5391),(3018,4302),(3022,10000),(3096,10000),(3120,10000),(3192,8908),
   (3208,6312),(3222,5817),(3250,10000),(3292,6033),(3312,8051),(3330,3823),(3360,9128),(3388,6312),
   (3468,7627),(3486,2874),(3516,8121),(3538,9554),(3540,7627),(3550,8305),(3558,5223),(3586,9379),
   (3652,6869),(3690,3889),(3772,4748),(3828,5223),(3880,5624),(3906,3754),(3912,7604),(3940,8148),
   (3948,4765),(3976,3296),(3982,6869),(4018,6438),(4026,1934),(4062,424),(4096,6954),(4150,10000),
   (4170,1617),(4192,5261),(4266,1062),(4270,10000),(4332,6882),(4402,6675),(4408,4510),(4440,5157),
   (4686,678),(4702,7324),(4752,4406),(4770,7530),(4830,7928),(4860,2509),(4872,1281),(4900,5197),
   (5032,5652),(5188,4183),(5196,3240),(5248,10000),(5262,5034)]

private def c0aabbb_0 : Table := [(739,13563),(743,13302),(751,15223),(757,13823),(761,12685)]

private theorem okc0aabbb_0 : c0aabbb_0.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_5 : Table := [(769,0),(773,13565),(787,13688),(797,13129),(809,13939)]

private theorem okc0aabbb_5 : c0aabbb_5.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_10 : Table := [(811,14765),(821,12551),(823,11545),(827,0),(829,13754)]

private theorem okc0aabbb_10 : c0aabbb_10.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_15 : Table := [(839,16463),(853,13929),(857,17537),(859,13894),(863,10000)]

private theorem okc0aabbb_15 : c0aabbb_15.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_20 : Table := [(877,13962),(881,12874),(883,11928),(887,14581),(907,10424)]

private theorem okc0aabbb_20 : c0aabbb_20.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_25 : Table := [(911,12122),(919,12509),(929,13880),(937,14373),(941,10302)]

private theorem okc0aabbb_25 : c0aabbb_25.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_30 : Table := [(947,14581),(953,13705),(967,13754),(971,10000),(977,13325)]

private theorem okc0aabbb_30 : c0aabbb_30.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_35 : Table := [(983,10000),(991,12648),(997,10872),(1009,11062),(1013,11693)]

private theorem okc0aabbb_35 : c0aabbb_35.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_40 : Table := [(1019,19379),(1021,10000),(1031,12730),(1033,12425),(1039,10000)]

private theorem okc0aabbb_40 : c0aabbb_40.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_45 : Table := [(1049,10000),(1051,11334),(1061,10000),(1063,11281),(1069,10555)]

private theorem okc0aabbb_45 : c0aabbb_45.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_50 : Table := [(1087,13240),(1091,13492),(1093,10605),(1097,16033),(1103,10000)]

private theorem okc0aabbb_50 : c0aabbb_50.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_55 : Table := [(1109,11261),(1117,10000),(1123,10425),(1129,11080),(1151,11195)]

private theorem okc0aabbb_55 : c0aabbb_55.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_60 : Table := [(1153,10289),(1163,16312),(1171,13461),(1181,13880),(1187,13296)]

private theorem okc0aabbb_60 : c0aabbb_60.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def c0aabbb_65 : Table := [(1193,10000),(1201,10000),(1213,14406),(1217,16869),(1223,11499)]

private theorem okc0aabbb_65 : c0aabbb_65.all (fits d0aabbb w0aabbb) = true := by decide +kernel

private def p0aabbb := c0aabbb_0 ++ c0aabbb_5 ++ c0aabbb_10 ++ c0aabbb_15 ++ c0aabbb_20 ++ c0aabbb_25 ++ c0aabbb_30 ++ c0aabbb_35 ++ c0aabbb_40 ++ c0aabbb_45 ++ c0aabbb_50 ++ c0aabbb_55 ++ c0aabbb_60 ++ c0aabbb_65

private theorem t0aabbb : impossible d0aabbb := by
  apply leaf d0aabbb w0aabbb p0aabbb
  · simp only [p0aabbb,List.all_append,okc0aabbb_0,okc0aabbb_5,okc0aabbb_10,okc0aabbb_15,okc0aabbb_20,okc0aabbb_25,okc0aabbb_30,okc0aabbb_35,okc0aabbb_40,okc0aabbb_45,okc0aabbb_50,okc0aabbb_55,okc0aabbb_60,okc0aabbb_65,Bool.and_self]
  all_goals decide +kernel

private theorem t0aabb : impossible d0aabb := branch d0aabb 1013 183 t0aabba t0aabbb

private theorem t0aab : impossible d0aab := branch d0aab 907 295 t0aaba t0aabb

private theorem t0aa : impossible d0aa := branch d0aa 823 310 t0aaa t0aab

private def d0ab := restrict d0a 827 118 false

private def w0ab : Table := [(118,83),(198,33),(262,92),(406,57),(442,79),(456,84),(502,100),(532,56),
   (562,100),(598,72),(652,90),(828,61),(838,26),(882,100),(888,20),(912,61),
   (940,61),(1000,69),(1002,43),(1066,29),(1098,100),(1108,100),(1126,15),(1218,90),
   (1246,37),(1398,92),(1456,67),(1468,71),(1486,48),(1498,29),(1548,91),(1570,65),
   (1602,100),(1680,33),(1738,62),(1746,65),(1756,92),(1762,61),(1798,56),(1816,100),
   (1830,84),(1840,76),(1872,57),(1956,34),(1972,98),(2016,33),(2032,76),(2056,100),
   (2070,64),(2106,75),(2152,94),(2158,72),(2166,62),(2170,72),(2190,75),(2196,33),
   (2232,90),(2238,76),(2248,100),(2262,88),(2292,20),(2326,100),(2380,98),(2418,64),
   (2458,67),(2472,62),(2548,100),(2586,36),(2746,100),(2890,73),(2938,60),(2940,62),
   (2970,70),(2988,85),(2992,42),(3016,41),(3018,56),(3022,85),(3096,97),(3120,97),
   (3192,84),(3208,57),(3222,70),(3250,100),(3292,50),(3312,83),(3330,53),(3360,86),
   (3388,57),(3426,100),(3468,71),(3486,54),(3516,79),(3538,100),(3540,71),(3550,100),
   (3558,59),(3586,99),(3652,68),(3690,34),(3772,16),(3828,59),(3880,46),(3906,28),
   (3912,69),(3940,69),(3948,48),(3976,68),(3982,67),(4018,80),(4026,33),(4062,12),
   (4096,57),(4150,94),(4170,30),(4192,36),(4266,25),(4270,100),(4332,59),(4402,67),
   (4408,25),(4440,52),(4686,6),(4702,71),(4752,52),(4770,74),(4830,71),(4860,33),
   (4872,25),(4900,51),(5032,65),(5080,64),(5188,30),(5196,31),(5248,52),(5262,71)]

private def c0ab_0 : Table := [(739,137),(743,130),(751,159),(757,153),(761,133)]

private theorem okc0ab_0 : c0ab_0.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_5 : Table := [(769,0),(773,143),(787,145),(797,134),(809,134)]

private theorem okc0ab_5 : c0ab_5.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_10 : Table := [(811,149),(821,123),(823,131),(827,100),(829,131)]

private theorem okc0ab_10 : c0ab_10.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_15 : Table := [(839,157),(853,132),(857,156),(859,135),(863,100)]

private theorem okc0ab_15 : c0ab_15.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_20 : Table := [(877,141),(881,133),(883,155),(887,132),(907,112)]

private theorem okc0ab_20 : c0ab_20.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_25 : Table := [(911,152),(919,118),(929,134),(937,134),(941,125)]

private theorem okc0ab_25 : c0ab_25.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_30 : Table := [(947,142),(953,133),(967,126),(971,100),(977,127)]

private theorem okc0ab_30 : c0ab_30.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_35 : Table := [(983,100),(991,119),(997,112),(1009,125),(1013,122)]

private theorem okc0ab_35 : c0ab_35.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_40 : Table := [(1019,190),(1021,100),(1031,135),(1033,120),(1039,117)]

private theorem okc0ab_40 : c0ab_40.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_45 : Table := [(1049,100),(1051,126),(1061,100),(1063,125),(1069,106)]

private theorem okc0ab_45 : c0ab_45.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_50 : Table := [(1087,131),(1091,131),(1093,109),(1097,150),(1103,100)]

private theorem okc0ab_50 : c0ab_50.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_55 : Table := [(1109,100),(1117,101),(1123,112),(1129,124),(1151,100)]

private theorem okc0ab_55 : c0ab_55.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_60 : Table := [(1153,104),(1163,157),(1171,134),(1181,120),(1187,168)]

private theorem okc0ab_60 : c0ab_60.all (fits d0ab w0ab) = true := by decide +kernel

private def c0ab_65 : Table := [(1193,100),(1201,100),(1213,185),(1217,158),(1223,101)]

private theorem okc0ab_65 : c0ab_65.all (fits d0ab w0ab) = true := by decide +kernel

private def p0ab := c0ab_0 ++ c0ab_5 ++ c0ab_10 ++ c0ab_15 ++ c0ab_20 ++ c0ab_25 ++ c0ab_30 ++ c0ab_35 ++ c0ab_40 ++ c0ab_45 ++ c0ab_50 ++ c0ab_55 ++ c0ab_60 ++ c0ab_65

private theorem t0ab : impossible d0ab := by
  apply leaf d0ab w0ab p0ab
  · simp only [p0ab,List.all_append,okc0ab_0,okc0ab_5,okc0ab_10,okc0ab_15,okc0ab_20,okc0ab_25,okc0ab_30,okc0ab_35,okc0ab_40,okc0ab_45,okc0ab_50,okc0ab_55,okc0ab_60,okc0ab_65,Bool.and_self]
  all_goals decide +kernel

private theorem t0a : impossible d0a := branch d0a 827 118 t0aa t0ab

private def d0b := restrict d0 769 112 false

private def d0ba := restrict d0b 827 118 true

private def d0baa := restrict d0ba 977 242 true

private def w0baa : Table := [(112,64),(198,33),(262,82),(406,58),(442,78),(456,90),(502,73),(532,77),
   (562,100),(598,63),(652,68),(828,57),(838,26),(882,100),(888,33),(912,59),
   (940,62),(1000,88),(1002,45),(1066,44),(1098,81),(1108,71),(1126,42),(1218,99),
   (1246,69),(1398,60),(1456,73),(1468,100),(1486,63),(1498,52),(1548,100),(1570,57),
   (1602,100),(1650,83),(1680,33),(1738,61),(1746,66),(1756,87),(1762,74),(1798,65),
   (1816,100),(1830,57),(1840,91),(1872,64),(1956,42),(1972,100),(2016,25),(2032,80),
   (2056,100),(2070,50),(2106,57),(2152,100),(2158,69),(2166,80),(2170,65),(2190,57),
   (2232,97),(2238,75),(2248,100),(2262,62),(2292,42),(2326,90),(2380,99),(2418,64),
   (2458,79),(2472,85),(2548,99),(2586,67),(2746,100),(2890,77),(2938,96),(2940,71),
   (2970,59),(2988,40),(2992,41),(3016,73),(3018,59),(3022,86),(3096,100),(3120,79),
   (3192,89),(3208,55),(3222,59),(3250,100),(3292,62),(3312,74),(3330,47),(3360,85),
   (3388,80),(3468,56),(3486,47),(3516,85),(3538,100),(3540,48),(3550,59),(3558,59),
   (3586,92),(3652,59),(3690,28),(3772,43),(3828,69),(3880,71),(3906,34),(3912,77),
   (3940,61),(3948,56),(3976,72),(3982,67),(4018,58),(4026,39),(4062,41),(4096,58),
   (4170,47),(4192,76),(4266,47),(4270,95),(4332,69),(4402,99),(4408,43),(4440,39),
   (4686,29),(4702,72),(4726,60),(4752,45),(4770,74),(4830,66),(4860,21),(4872,38),
   (4900,62),(5032,75),(5188,41),(5196,25),(5248,96),(5262,68)]

private def c0baa_0 : Table := [(739,138),(743,140),(751,159),(757,148),(761,125)]

private theorem okc0baa_0 : c0baa_0.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_5 : Table := [(769,128),(773,144),(787,135),(797,101),(809,133)]

private theorem okc0baa_5 : c0baa_5.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_10 : Table := [(811,146),(821,146),(823,138),(827,0),(829,134)]

private theorem okc0baa_10 : c0baa_10.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_15 : Table := [(839,123),(853,152),(857,156),(859,150),(863,100)]

private theorem okc0baa_15 : c0baa_15.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_20 : Table := [(877,159),(881,143),(883,132),(887,141),(907,141)]

private theorem okc0baa_20 : c0baa_20.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_25 : Table := [(911,116),(919,107),(929,133),(937,148),(941,121)]

private theorem okc0baa_25 : c0baa_25.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_30 : Table := [(947,122),(953,125),(967,135),(971,100),(977,0)]

private theorem okc0baa_30 : c0baa_30.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_35 : Table := [(983,100),(991,119),(997,121),(1009,147),(1013,156)]

private theorem okc0baa_35 : c0baa_35.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_40 : Table := [(1019,192),(1021,100),(1031,134),(1033,143),(1039,121)]

private theorem okc0baa_40 : c0baa_40.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_45 : Table := [(1049,113),(1051,132),(1061,126),(1063,139),(1069,128)]

private theorem okc0baa_45 : c0baa_45.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_50 : Table := [(1087,138),(1091,132),(1093,130),(1097,144),(1103,100)]

private theorem okc0baa_50 : c0baa_50.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_55 : Table := [(1109,100),(1117,127),(1123,141),(1129,126),(1151,100)]

private theorem okc0baa_55 : c0baa_55.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_60 : Table := [(1153,128),(1163,155),(1171,134),(1181,133),(1187,172)]

private theorem okc0baa_60 : c0baa_60.all (fits d0baa w0baa) = true := by decide +kernel

private def c0baa_65 : Table := [(1193,125),(1201,100),(1213,140),(1217,167),(1223,142)]

private theorem okc0baa_65 : c0baa_65.all (fits d0baa w0baa) = true := by decide +kernel

private def p0baa := c0baa_0 ++ c0baa_5 ++ c0baa_10 ++ c0baa_15 ++ c0baa_20 ++ c0baa_25 ++ c0baa_30 ++ c0baa_35 ++ c0baa_40 ++ c0baa_45 ++ c0baa_50 ++ c0baa_55 ++ c0baa_60 ++ c0baa_65

private theorem t0baa : impossible d0baa := by
  apply leaf d0baa w0baa p0baa
  · simp only [p0baa,List.all_append,okc0baa_0,okc0baa_5,okc0baa_10,okc0baa_15,okc0baa_20,okc0baa_25,okc0baa_30,okc0baa_35,okc0baa_40,okc0baa_45,okc0baa_50,okc0baa_55,okc0baa_60,okc0baa_65,Bool.and_self]
  all_goals decide +kernel

private def d0bab := restrict d0ba 977 242 false

private def w0bab : Table := [(112,7158),(198,2553),(262,8041),(406,6086),(442,7539),(456,8390),(502,9496),(532,7470),
   (562,4766),(598,8157),(652,6585),(828,4145),(838,3532),(882,10000),(888,894),(912,6298),
   (940,7021),(1000,6316),(1002,3853),(1066,4316),(1098,8651),(1108,7671),(1126,3629),(1218,9807),
   (1246,5579),(1398,8013),(1456,5966),(1468,8112),(1486,5652),(1498,5191),(1548,10000),(1570,6830),
   (1602,10000),(1650,5464),(1680,3730),(1738,6940),(1746,5972),(1756,9583),(1762,7317),(1798,6883),
   (1816,9526),(1830,5464),(1840,9566),(1872,7683),(1956,4115),(1972,10000),(2016,3978),(2032,9251),
   (2056,10000),(2070,4570),(2106,5455),(2152,8698),(2158,7704),(2166,7136),(2170,7751),(2190,5455),
   (2196,3979),(2232,9934),(2238,5821),(2248,10000),(2262,8909),(2292,2553),(2326,8859),(2380,10000),
   (2418,5303),(2458,7554),(2472,6406),(2548,10000),(2586,6341),(2746,10000),(2890,7633),(2938,8870),
   (2940,5003),(2970,5922),(2988,8101),(2992,4826),(3016,6301),(3018,5592),(3022,9167),(3096,10000),
   (3120,8984),(3192,7640),(3208,6147),(3222,5922),(3250,10000),(3292,5464),(3312,6913),(3330,4270),
   (3360,7530),(3388,6147),(3468,5684),(3486,3796),(3516,6717),(3538,8823),(3540,8983),(3550,8723),
   (3558,4034),(3586,8457),(3652,6215),(3690,3343),(3772,4536),(3828,5175),(3880,6298),(3906,2926),
   (3912,6330),(3940,7497),(3948,5611),(3976,2549),(3982,6022),(4018,7447),(4026,3362),(4062,2878),
   (4096,6732),(4150,10000),(4170,3210),(4192,5430),(4266,1908),(4270,8523),(4332,5565),(4402,6021),
   (4408,4545),(4440,3781),(4686,2461),(4702,8040),(4726,4226),(4752,4008),(4770,6468),(4830,6576),
   (4860,2446),(4872,2979),(4900,5812),(5032,5855),(5188,4078),(5196,4103),(5248,9246),(5262,6102)]

private def c0bab_0 : Table := [(739,14012),(743,13351),(751,14034),(757,13796),(761,12801)]

private theorem okc0bab_0 : c0bab_0.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_5 : Table := [(769,12041),(773,13853),(787,13853),(797,12839),(809,15207)]

private theorem okc0bab_5 : c0bab_5.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_10 : Table := [(811,14470),(821,12120),(823,13362),(827,0),(829,12926)]

private theorem okc0bab_10 : c0bab_10.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_15 : Table := [(839,16406),(853,13292),(857,16141),(859,13600),(863,10000)]

private theorem okc0bab_15 : c0bab_15.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_20 : Table := [(877,14034),(881,13043),(883,11888),(887,14633),(907,12878)]

private theorem okc0bab_20 : c0bab_20.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_25 : Table := [(911,11679),(919,11613),(929,12553),(937,14563),(941,11404)]

private theorem okc0bab_25 : c0bab_25.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_30 : Table := [(947,13477),(953,12187),(967,12926),(971,10000),(977,11251)]

private theorem okc0bab_30 : c0bab_30.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_35 : Table := [(983,10000),(991,11336),(997,12613),(1009,11908),(1013,15168)]

private theorem okc0bab_35 : c0bab_35.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_40 : Table := [(1019,18457),(1021,14174),(1031,11778),(1033,12492),(1039,12613)]

private theorem okc0bab_40 : c0bab_40.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_45 : Table := [(1049,10419),(1051,10000),(1061,10000),(1063,12979),(1069,12461)]

private theorem okc0bab_45 : c0bab_45.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_50 : Table := [(1087,13270),(1091,12554),(1093,12928),(1097,14115),(1103,10000)]

private theorem okc0bab_50 : c0bab_50.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_55 : Table := [(1109,10000),(1117,11159),(1123,12404),(1129,13532),(1151,10000)]

private theorem okc0bab_55 : c0bab_55.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_60 : Table := [(1153,12461),(1163,16147),(1171,13160),(1181,10894),(1187,12549)]

private theorem okc0bab_60 : c0bab_60.all (fits d0bab w0bab) = true := by decide +kernel

private def c0bab_65 : Table := [(1193,10000),(1201,10000),(1213,12867),(1217,16023),(1223,12196)]

private theorem okc0bab_65 : c0bab_65.all (fits d0bab w0bab) = true := by decide +kernel

private def p0bab := c0bab_0 ++ c0bab_5 ++ c0bab_10 ++ c0bab_15 ++ c0bab_20 ++ c0bab_25 ++ c0bab_30 ++ c0bab_35 ++ c0bab_40 ++ c0bab_45 ++ c0bab_50 ++ c0bab_55 ++ c0bab_60 ++ c0bab_65

private theorem t0bab : impossible d0bab := by
  apply leaf d0bab w0bab p0bab
  · simp only [p0bab,List.all_append,okc0bab_0,okc0bab_5,okc0bab_10,okc0bab_15,okc0bab_20,okc0bab_25,okc0bab_30,okc0bab_35,okc0bab_40,okc0bab_45,okc0bab_50,okc0bab_55,okc0bab_60,okc0bab_65,Bool.and_self]
  all_goals decide +kernel

private theorem t0ba : impossible d0ba := branch d0ba 977 242 t0baa t0bab

private def d0bb := restrict d0b 827 118 false

private def w0bb : Table := [(112,49),(118,88),(198,31),(262,92),(406,70),(442,83),(456,59),(502,100),
   (532,63),(562,100),(598,81),(652,61),(828,47),(838,41),(882,100),(888,31),
   (912,66),(940,63),(1000,65),(1002,37),(1066,51),(1098,68),(1108,90),(1126,43),
   (1218,71),(1246,57),(1398,69),(1456,69),(1468,79),(1486,65),(1498,53),(1548,73),
   (1570,58),(1602,100),(1650,68),(1680,36),(1738,69),(1746,73),(1756,81),(1762,76),
   (1798,74),(1816,90),(1830,65),(1840,85),(1872,52),(1956,50),(1972,100),(2016,38),
   (2032,92),(2056,100),(2070,64),(2106,66),(2152,89),(2158,69),(2166,77),(2170,88),
   (2190,66),(2196,27),(2232,68),(2238,76),(2248,100),(2262,78),(2292,38),(2326,100),
   (2380,100),(2418,70),(2458,57),(2472,49),(2548,100),(2586,58),(2746,100),(2890,78),
   (2938,70),(2940,49),(2970,60),(2988,73),(2992,69),(3016,80),(3018,53),(3022,95),
   (3096,100),(3120,72),(3192,75),(3208,49),(3222,62),(3250,74),(3292,68),(3312,61),
   (3330,49),(3360,64),(3388,73),(3426,84),(3468,49),(3486,38),(3516,64),(3538,94),
   (3540,47),(3550,88),(3558,42),(3586,95),(3652,58),(3690,38),(3772,35),(3828,42),
   (3880,70),(3906,19),(3912,72),(3940,62),(3948,33),(3976,67),(3982,64),(4018,62),
   (4026,24),(4062,38),(4096,54),(4150,92),(4170,28),(4192,39),(4266,16),(4270,100),
   (4332,72),(4402,73),(4408,34),(4440,56),(4686,20),(4702,75),(4726,70),(4752,68),
   (4770,61),(4830,59),(4860,43),(4872,26),(4900,50),(5032,64),(5080,59),(5188,40),
   (5196,35),(5248,74),(5262,49)]

private def c0bb_0 : Table := [(739,148),(743,135),(751,142),(757,139),(761,133)]

private theorem okc0bb_0 : c0bb_0.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_5 : Table := [(769,127),(773,142),(787,130),(797,138),(809,149)]

private theorem okc0bb_5 : c0bb_5.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_10 : Table := [(811,133),(821,147),(823,124),(827,100),(829,130)]

private theorem okc0bb_10 : c0bb_10.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_15 : Table := [(839,141),(853,140),(857,148),(859,138),(863,100)]

private theorem okc0bb_15 : c0bb_15.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_20 : Table := [(877,141),(881,124),(883,132),(887,140),(907,139)]

private theorem okc0bb_20 : c0bb_20.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_25 : Table := [(911,158),(919,138),(929,131),(937,130),(941,116)]

private theorem okc0bb_25 : c0bb_25.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_30 : Table := [(947,137),(953,131),(967,119),(971,100),(977,120)]

private theorem okc0bb_30 : c0bb_30.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_35 : Table := [(983,102),(991,114),(997,116),(1009,118),(1013,136)]

private theorem okc0bb_35 : c0bb_35.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_40 : Table := [(1019,168),(1021,100),(1031,125),(1033,119),(1039,116)]

private theorem okc0bb_40 : c0bb_40.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_45 : Table := [(1049,100),(1051,111),(1061,103),(1063,126),(1069,120)]

private theorem okc0bb_45 : c0bb_45.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_50 : Table := [(1087,141),(1091,131),(1093,109),(1097,142),(1103,100)]

private theorem okc0bb_50 : c0bb_50.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_55 : Table := [(1109,100),(1117,108),(1123,129),(1129,141),(1151,100)]

private theorem okc0bb_55 : c0bb_55.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_60 : Table := [(1153,120),(1163,149),(1171,130),(1181,105),(1187,167)]

private theorem okc0bb_60 : c0bb_60.all (fits d0bb w0bb) = true := by decide +kernel

private def c0bb_65 : Table := [(1193,111),(1201,100),(1213,173),(1217,137),(1223,123)]

private theorem okc0bb_65 : c0bb_65.all (fits d0bb w0bb) = true := by decide +kernel

private def p0bb := c0bb_0 ++ c0bb_5 ++ c0bb_10 ++ c0bb_15 ++ c0bb_20 ++ c0bb_25 ++ c0bb_30 ++ c0bb_35 ++ c0bb_40 ++ c0bb_45 ++ c0bb_50 ++ c0bb_55 ++ c0bb_60 ++ c0bb_65

private theorem t0bb : impossible d0bb := by
  apply leaf d0bb w0bb p0bb
  · simp only [p0bb,List.all_append,okc0bb_0,okc0bb_5,okc0bb_10,okc0bb_15,okc0bb_20,okc0bb_25,okc0bb_30,okc0bb_35,okc0bb_40,okc0bb_45,okc0bb_50,okc0bb_55,okc0bb_60,okc0bb_65,Bool.and_self]
  all_goals decide +kernel

private theorem t0b : impossible d0b := branch d0b 827 118 t0ba t0bb

private theorem t0 : impossible d0 := branch d0 769 112 t0a t0b

theorem obstruction (a : ℕ → ℕ) (h : fixed a) : ¬ covers a :=

  t0 a h (fun _ => rfl)

end ObstacleExtension130

#print axioms ObstacleExtension130.obstruction
