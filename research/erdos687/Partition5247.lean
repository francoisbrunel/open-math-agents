import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.List.Intervals
import Mathlib.Tactic
import Enumeration1223

namespace Partition5247
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def early : List (ℕ × ℕ) :=
  [(2,1), (3,2), (5,4), (7,4), (11,6), (13,5), (17,8), (19,3),
    (23,12), (29,8), (31,28), (37,9), (41,13), (43,5), (47,16), (53,19),
    (59,33), (61,6), (67,30), (71,24), (73,17), (79,6), (83,66), (89,25),
    (97,25), (101,7), (103,52), (107,35), (109,4), (113,40), (127,43), (131,31),
    (137,10), (139,82), (149,16), (151,16), (157,122), (163,53), (167,14), (173,152),
    (179,103), (181,156), (191,144), (193,34), (197,41), (199,192), (211,146), (223,164),
    (227,122), (229,31), (233,207), (239,78), (241,82), (251,142), (257,88), (263,132),
    (269,45), (271,6), (277,25), (281,133), (283,26), (293,110), (307,22), (311,52),
    (313,140), (317,127), (331,168), (337,272), (347,152), (349,201), (353,167), (359,65),
    (367,76), (373,326), (379,170), (383,12), (389,229), (397,132), (401,363), (409,317),
    (419,412), (421,366), (431,180), (433,270), (439,106), (443,190), (449,352), (457,208),
    (461,79), (463,279), (467,374), (479,378), (487,175), (491,158), (499,418), (503,157),
    (509,464), (521,331), (523,472), (541,36), (547,100), (557,362), (563,388), (569,51),
    (571,67), (577,376), (587,486), (593,448), (599,202), (601,127), (607,374), (613,356),
    (617,191)]

def late : List (ℕ × ℕ) :=
  [(619,381), (631,346), (641,126), (643,577), (647,442), (653,494), (659,645), (661,430),
    (673,387), (677,370), (683,651), (691,583), (701,286), (709,385), (719,672), (727,143),
    (733,47), (739,582), (743,680), (751,73), (757,341), (761,630), (769,112), (773,262),
    (787,182), (797,502), (809,644), (811,116), (821,104), (823,194), (827,118), (829,532),
    (839,194), (853,633), (857,456), (859,80), (863,566), (877,591), (881,297), (883,652),
    (887,331), (907,295), (911,197), (919,265), (929,198), (937,598), (941,18), (947,451),
    (953,727), (967,38), (971,859), (977,188), (983,50), (991,476), (997,129), (1009,230),
    (1013,912), (1019,194), (1021,477), (1031,828), (1033,213), (1039,940), (1049,499), (1051,405),
    (1061,1009), (1063,620), (1069,963), (1087,1071), (1091,406), (1093,669), (1097,859), (1103,1093),
    (1109,752), (1117,675), (1123,693), (1129,838), (1151,955), (1153,74), (1163,882), (1171,399),
    (1181,888), (1187,415), (1193,162), (1201,1066), (1213,562), (1217,1002), (1223,140)]

def origin : ℕ := 0x1e7f950f1d645c69b3d50011a3df3015a6abcc5a7d60264298e6ffd8fafab4069f6f9651183c22bea57b5a46905ddc34b9fdea0a2b2c0ae0e771b2a53f7bf1d9d4fd7dd58a2d2b69f32eaccf8676cdf74f700b604796b0b1674f918a8a49a525fdbff39842e92a6f96fe1fdccf6348f1146e6841a03a3173cb158f8ff33dd08dbc6f9c5390c1e088f468a896624fc0d7ef4b08c67c31d6defb67d388c488ce703b4ae574bb2d329d212324db8bf18317e74f2da2b82351a29c9e54851c55077102653dbc3394c75eb1b1d5b4f06663cd9105952c15

def hits (n : ℕ) (row : ℕ × ℕ) : Bool := n % row.1 == row.2

def positions (l u : ℕ) := (List.Ico l u).filter fun n => !(early.any (hits n))
def survivors := positions 1 5248
private theorem split_at (l m u : ℕ) (h : l ≤ m) (h' : m ≤ u) :
    positions l u = positions l m ++ positions m u := by
  simp only [positions,← List.filter_append,List.Ico.append_consecutive h h']

private theorem part1_41 : positions 1 41 = [] := by decide +kernel

private theorem part41_61 : positions 41 61 = [] := by decide +kernel

private theorem part61_82 : positions 61 82 = [] := by decide +kernel

private theorem part41_82 : positions 41 82 = [] := by
  rw [split_at 41 61 82 (by decide) (by decide), part41_61, part61_82]
  all_goals rfl

private theorem part1_82 : positions 1 82 = [] := by
  rw [split_at 1 41 82 (by decide) (by decide), part1_41, part41_82]
  all_goals rfl

private theorem part82_102 : positions 82 102 = [] := by decide +kernel

private theorem part102_123 : positions 102 123 = [112,118] := by decide +kernel

private theorem part82_123 : positions 82 123 = [112,118] := by
  rw [split_at 82 102 123 (by decide) (by decide), part82_102, part102_123]
  all_goals rfl

private theorem part123_143 : positions 123 143 = [126] := by decide +kernel

private theorem part143_164 : positions 143 164 = [] := by decide +kernel

private theorem part123_164 : positions 123 164 = [126] := by
  rw [split_at 123 143 164 (by decide) (by decide), part123_143, part143_164]
  all_goals rfl

private theorem part82_164 : positions 82 164 = [112,118,126] := by
  rw [split_at 82 123 164 (by decide) (by decide), part82_123, part123_164]
  all_goals rfl

private theorem part1_164 : positions 1 164 = [112,118,126] := by
  rw [split_at 1 82 164 (by decide) (by decide), part1_82, part82_164]
  all_goals rfl

private theorem part164_184 : positions 164 184 = [] := by decide +kernel

private theorem part184_205 : positions 184 205 = [198] := by decide +kernel

private theorem part164_205 : positions 164 205 = [198] := by
  rw [split_at 164 184 205 (by decide) (by decide), part164_184, part184_205]
  all_goals rfl

private theorem part205_225 : positions 205 225 = [] := by decide +kernel

private theorem part225_246 : positions 225 246 = [] := by decide +kernel

private theorem part205_246 : positions 205 246 = [] := by
  rw [split_at 205 225 246 (by decide) (by decide), part205_225, part225_246]
  all_goals rfl

private theorem part164_246 : positions 164 246 = [198] := by
  rw [split_at 164 205 246 (by decide) (by decide), part164_205, part205_246]
  all_goals rfl

private theorem part246_266 : positions 246 266 = [262] := by decide +kernel

private theorem part266_287 : positions 266 287 = [286] := by decide +kernel

private theorem part246_287 : positions 246 287 = [262,286] := by
  rw [split_at 246 266 287 (by decide) (by decide), part246_266, part266_287]
  all_goals rfl

private theorem part287_307 : positions 287 307 = [] := by decide +kernel

private theorem part307_328 : positions 307 328 = [] := by decide +kernel

private theorem part287_328 : positions 287 328 = [] := by
  rw [split_at 287 307 328 (by decide) (by decide), part287_307, part307_328]
  all_goals rfl

private theorem part246_328 : positions 246 328 = [262,286] := by
  rw [split_at 246 287 328 (by decide) (by decide), part246_287, part287_328]
  all_goals rfl

private theorem part164_328 : positions 164 328 = [198,262,286] := by
  rw [split_at 164 246 328 (by decide) (by decide), part164_246, part246_328]
  all_goals rfl

private theorem part1_328 : positions 1 328 = [112,118,126,198,262,286] := by
  rw [split_at 1 164 328 (by decide) (by decide), part1_164, part164_328]
  all_goals rfl

private theorem part328_348 : positions 328 348 = [346] := by decide +kernel

private theorem part348_369 : positions 348 369 = [] := by decide +kernel

private theorem part328_369 : positions 328 369 = [346] := by
  rw [split_at 328 348 369 (by decide) (by decide), part328_348, part348_369]
  all_goals rfl

private theorem part369_389 : positions 369 389 = [370] := by decide +kernel

private theorem part389_410 : positions 389 410 = [406] := by decide +kernel

private theorem part369_410 : positions 369 410 = [370,406] := by
  rw [split_at 369 389 410 (by decide) (by decide), part369_389, part389_410]
  all_goals rfl

private theorem part328_410 : positions 328 410 = [346,370,406] := by
  rw [split_at 328 369 410 (by decide) (by decide), part328_369, part369_410]
  all_goals rfl

private theorem part410_430 : positions 410 430 = [] := by decide +kernel

private theorem part430_451 : positions 430 451 = [430,442] := by decide +kernel

private theorem part410_451 : positions 410 451 = [430,442] := by
  rw [split_at 410 430 451 (by decide) (by decide), part410_430, part430_451]
  all_goals rfl

private theorem part451_471 : positions 451 471 = [456] := by decide +kernel

private theorem part471_492 : positions 471 492 = [] := by decide +kernel

private theorem part451_492 : positions 451 492 = [456] := by
  rw [split_at 451 471 492 (by decide) (by decide), part451_471, part471_492]
  all_goals rfl

private theorem part410_492 : positions 410 492 = [430,442,456] := by
  rw [split_at 410 451 492 (by decide) (by decide), part410_451, part451_492]
  all_goals rfl

private theorem part328_492 : positions 328 492 = [346,370,406,430,442,456] := by
  rw [split_at 328 410 492 (by decide) (by decide), part328_410, part410_492]
  all_goals rfl

private theorem part492_512 : positions 492 512 = [502] := by decide +kernel

private theorem part512_533 : positions 512 533 = [532] := by decide +kernel

private theorem part492_533 : positions 492 533 = [502,532] := by
  rw [split_at 492 512 533 (by decide) (by decide), part492_512, part512_533]
  all_goals rfl

private theorem part533_553 : positions 533 553 = [] := by decide +kernel

private theorem part553_574 : positions 553 574 = [562] := by decide +kernel

private theorem part533_574 : positions 533 574 = [562] := by
  rw [split_at 533 553 574 (by decide) (by decide), part533_553, part553_574]
  all_goals rfl

private theorem part492_574 : positions 492 574 = [502,532,562] := by
  rw [split_at 492 533 574 (by decide) (by decide), part492_533, part533_574]
  all_goals rfl

private theorem part574_594 : positions 574 594 = [582] := by decide +kernel

private theorem part594_615 : positions 594 615 = [598] := by decide +kernel

private theorem part574_615 : positions 574 615 = [582,598] := by
  rw [split_at 574 594 615 (by decide) (by decide), part574_594, part594_615]
  all_goals rfl

private theorem part615_635 : positions 615 635 = [] := by decide +kernel

private theorem part635_656 : positions 635 656 = [652] := by decide +kernel

private theorem part615_656 : positions 615 656 = [652] := by
  rw [split_at 615 635 656 (by decide) (by decide), part615_635, part635_656]
  all_goals rfl

private theorem part574_656 : positions 574 656 = [582,598,652] := by
  rw [split_at 574 615 656 (by decide) (by decide), part574_615, part615_656]
  all_goals rfl

private theorem part492_656 : positions 492 656 = [502,532,562,582,598,652] := by
  rw [split_at 492 574 656 (by decide) (by decide), part492_574, part574_656]
  all_goals rfl

private theorem part328_656 : positions 328 656 = [346,370,406,430,442,456,502,532,562,582,598,652] := by
  rw [split_at 328 492 656 (by decide) (by decide), part328_492, part492_656]
  all_goals rfl

private theorem part1_656 : positions 1 656 = [112,118,126,198,262,286,346,370,406,430,442,456,502,532,562,582,598,652] := by
  rw [split_at 1 328 656 (by decide) (by decide), part1_328, part328_656]
  all_goals rfl

private theorem part656_676 : positions 656 676 = [672] := by decide +kernel

private theorem part676_697 : positions 676 697 = [] := by decide +kernel

private theorem part656_697 : positions 656 697 = [672] := by
  rw [split_at 656 676 697 (by decide) (by decide), part656_676, part676_697]
  all_goals rfl

private theorem part697_717 : positions 697 717 = [] := by decide +kernel

private theorem part717_738 : positions 717 738 = [] := by decide +kernel

private theorem part697_738 : positions 697 738 = [] := by
  rw [split_at 697 717 738 (by decide) (by decide), part697_717, part717_738]
  all_goals rfl

private theorem part656_738 : positions 656 738 = [672] := by
  rw [split_at 656 697 738 (by decide) (by decide), part656_697, part697_738]
  all_goals rfl

private theorem part738_758 : positions 738 758 = [] := by decide +kernel

private theorem part758_779 : positions 758 779 = [] := by decide +kernel

private theorem part738_779 : positions 738 779 = [] := by
  rw [split_at 738 758 779 (by decide) (by decide), part738_758, part758_779]
  all_goals rfl

private theorem part779_799 : positions 779 799 = [780] := by decide +kernel

private theorem part799_820 : positions 799 820 = [] := by decide +kernel

private theorem part779_820 : positions 779 820 = [780] := by
  rw [split_at 779 799 820 (by decide) (by decide), part779_799, part799_820]
  all_goals rfl

private theorem part738_820 : positions 738 820 = [780] := by
  rw [split_at 738 779 820 (by decide) (by decide), part738_779, part779_820]
  all_goals rfl

private theorem part656_820 : positions 656 820 = [672,780] := by
  rw [split_at 656 738 820 (by decide) (by decide), part656_738, part738_820]
  all_goals rfl

private theorem part820_840 : positions 820 840 = [828,838] := by decide +kernel

private theorem part840_861 : positions 840 861 = [] := by decide +kernel

private theorem part820_861 : positions 820 861 = [828,838] := by
  rw [split_at 820 840 861 (by decide) (by decide), part820_840, part840_861]
  all_goals rfl

private theorem part861_881 : positions 861 881 = [870] := by decide +kernel

private theorem part881_902 : positions 881 902 = [882,888] := by decide +kernel

private theorem part861_902 : positions 861 902 = [870,882,888] := by
  rw [split_at 861 881 902 (by decide) (by decide), part861_881, part881_902]
  all_goals rfl

private theorem part820_902 : positions 820 902 = [828,838,870,882,888] := by
  rw [split_at 820 861 902 (by decide) (by decide), part820_861, part861_902]
  all_goals rfl

private theorem part902_922 : positions 902 922 = [912] := by decide +kernel

private theorem part922_943 : positions 922 943 = [940] := by decide +kernel

private theorem part902_943 : positions 902 943 = [912,940] := by
  rw [split_at 902 922 943 (by decide) (by decide), part902_922, part922_943]
  all_goals rfl

private theorem part943_963 : positions 943 963 = [] := by decide +kernel

private theorem part963_984 : positions 963 984 = [] := by decide +kernel

private theorem part943_984 : positions 943 984 = [] := by
  rw [split_at 943 963 984 (by decide) (by decide), part943_963, part963_984]
  all_goals rfl

private theorem part902_984 : positions 902 984 = [912,940] := by
  rw [split_at 902 943 984 (by decide) (by decide), part902_943, part943_984]
  all_goals rfl

private theorem part820_984 : positions 820 984 = [828,838,870,882,888,912,940] := by
  rw [split_at 820 902 984 (by decide) (by decide), part820_902, part902_984]
  all_goals rfl

private theorem part656_984 : positions 656 984 = [672,780,828,838,870,882,888,912,940] := by
  rw [split_at 656 820 984 (by decide) (by decide), part656_820, part820_984]
  all_goals rfl

private theorem part984_1004 : positions 984 1004 = [1000,1002] := by decide +kernel

private theorem part1004_1025 : positions 1004 1025 = [] := by decide +kernel

private theorem part984_1025 : positions 984 1025 = [1000,1002] := by
  rw [split_at 984 1004 1025 (by decide) (by decide), part984_1004, part1004_1025]
  all_goals rfl

private theorem part1025_1045 : positions 1025 1045 = [] := by decide +kernel

private theorem part1045_1066 : positions 1045 1066 = [1060] := by decide +kernel

private theorem part1025_1066 : positions 1025 1066 = [1060] := by
  rw [split_at 1025 1045 1066 (by decide) (by decide), part1025_1045, part1045_1066]
  all_goals rfl

private theorem part984_1066 : positions 984 1066 = [1000,1002,1060] := by
  rw [split_at 984 1025 1066 (by decide) (by decide), part984_1025, part1025_1066]
  all_goals rfl

private theorem part1066_1086 : positions 1066 1086 = [1066] := by decide +kernel

private theorem part1086_1107 : positions 1086 1107 = [1098] := by decide +kernel

private theorem part1066_1107 : positions 1066 1107 = [1066,1098] := by
  rw [split_at 1066 1086 1107 (by decide) (by decide), part1066_1086, part1086_1107]
  all_goals rfl

private theorem part1107_1127 : positions 1107 1127 = [1108,1126] := by decide +kernel

private theorem part1127_1148 : positions 1127 1148 = [] := by decide +kernel

private theorem part1107_1148 : positions 1107 1148 = [1108,1126] := by
  rw [split_at 1107 1127 1148 (by decide) (by decide), part1107_1127, part1127_1148]
  all_goals rfl

private theorem part1066_1148 : positions 1066 1148 = [1066,1098,1108,1126] := by
  rw [split_at 1066 1107 1148 (by decide) (by decide), part1066_1107, part1107_1148]
  all_goals rfl

private theorem part984_1148 : positions 984 1148 = [1000,1002,1060,1066,1098,1108,1126] := by
  rw [split_at 984 1066 1148 (by decide) (by decide), part984_1066, part1066_1148]
  all_goals rfl

private theorem part1148_1168 : positions 1148 1168 = [] := by decide +kernel

private theorem part1168_1189 : positions 1168 1189 = [] := by decide +kernel

private theorem part1148_1189 : positions 1148 1189 = [] := by
  rw [split_at 1148 1168 1189 (by decide) (by decide), part1148_1168, part1168_1189]
  all_goals rfl

private theorem part1189_1209 : positions 1189 1209 = [] := by decide +kernel

private theorem part1209_1230 : positions 1209 1230 = [1218] := by decide +kernel

private theorem part1189_1230 : positions 1189 1230 = [1218] := by
  rw [split_at 1189 1209 1230 (by decide) (by decide), part1189_1209, part1209_1230]
  all_goals rfl

private theorem part1148_1230 : positions 1148 1230 = [1218] := by
  rw [split_at 1148 1189 1230 (by decide) (by decide), part1148_1189, part1189_1230]
  all_goals rfl

private theorem part1230_1250 : positions 1230 1250 = [1246] := by decide +kernel

private theorem part1250_1271 : positions 1250 1271 = [] := by decide +kernel

private theorem part1230_1271 : positions 1230 1271 = [1246] := by
  rw [split_at 1230 1250 1271 (by decide) (by decide), part1230_1250, part1250_1271]
  all_goals rfl

private theorem part1271_1291 : positions 1271 1291 = [] := by decide +kernel

private theorem part1291_1312 : positions 1291 1312 = [] := by decide +kernel

private theorem part1271_1312 : positions 1271 1312 = [] := by
  rw [split_at 1271 1291 1312 (by decide) (by decide), part1271_1291, part1291_1312]
  all_goals rfl

private theorem part1230_1312 : positions 1230 1312 = [1246] := by
  rw [split_at 1230 1271 1312 (by decide) (by decide), part1230_1271, part1271_1312]
  all_goals rfl

private theorem part1148_1312 : positions 1148 1312 = [1218,1246] := by
  rw [split_at 1148 1230 1312 (by decide) (by decide), part1148_1230, part1230_1312]
  all_goals rfl

private theorem part984_1312 : positions 984 1312 = [1000,1002,1060,1066,1098,1108,1126,1218,1246] := by
  rw [split_at 984 1148 1312 (by decide) (by decide), part984_1148, part1148_1312]
  all_goals rfl

private theorem part656_1312 : positions 656 1312 = [672,780,828,838,870,882,888,912,940,1000,1002,1060,1066,1098,1108,1126,1218,1246] := by
  rw [split_at 656 984 1312 (by decide) (by decide), part656_984, part984_1312]
  all_goals rfl

private theorem part1_1312 : positions 1 1312 = [112,118,126,198,262,286,346,370,406,430,442,456,502,532,562,582,598,652,672,780,828,838,870,882,888,912,940,1000,1002,1060,1066,1098,1108,1126,1218,1246] := by
  rw [split_at 1 656 1312 (by decide) (by decide), part1_656, part656_1312]
  all_goals rfl

private theorem part1312_1332 : positions 1312 1332 = [] := by decide +kernel

private theorem part1332_1353 : positions 1332 1353 = [] := by decide +kernel

private theorem part1312_1353 : positions 1312 1353 = [] := by
  rw [split_at 1312 1332 1353 (by decide) (by decide), part1312_1332, part1332_1353]
  all_goals rfl

private theorem part1353_1373 : positions 1353 1373 = [] := by decide +kernel

private theorem part1373_1394 : positions 1373 1394 = [] := by decide +kernel

private theorem part1353_1394 : positions 1353 1394 = [] := by
  rw [split_at 1353 1373 1394 (by decide) (by decide), part1353_1373, part1373_1394]
  all_goals rfl

private theorem part1312_1394 : positions 1312 1394 = [] := by
  rw [split_at 1312 1353 1394 (by decide) (by decide), part1312_1353, part1353_1394]
  all_goals rfl

private theorem part1394_1414 : positions 1394 1414 = [1398,1408] := by decide +kernel

private theorem part1414_1435 : positions 1414 1435 = [] := by decide +kernel

private theorem part1394_1435 : positions 1394 1435 = [1398,1408] := by
  rw [split_at 1394 1414 1435 (by decide) (by decide), part1394_1414, part1414_1435]
  all_goals rfl

private theorem part1435_1455 : positions 1435 1455 = [] := by decide +kernel

private theorem part1455_1476 : positions 1455 1476 = [1456,1468] := by decide +kernel

private theorem part1435_1476 : positions 1435 1476 = [1456,1468] := by
  rw [split_at 1435 1455 1476 (by decide) (by decide), part1435_1455, part1455_1476]
  all_goals rfl

private theorem part1394_1476 : positions 1394 1476 = [1398,1408,1456,1468] := by
  rw [split_at 1394 1435 1476 (by decide) (by decide), part1394_1435, part1435_1476]
  all_goals rfl

private theorem part1312_1476 : positions 1312 1476 = [1398,1408,1456,1468] := by
  rw [split_at 1312 1394 1476 (by decide) (by decide), part1312_1394, part1394_1476]
  all_goals rfl

private theorem part1476_1496 : positions 1476 1496 = [1486] := by decide +kernel

private theorem part1496_1517 : positions 1496 1517 = [1498] := by decide +kernel

private theorem part1476_1517 : positions 1476 1517 = [1486,1498] := by
  rw [split_at 1476 1496 1517 (by decide) (by decide), part1476_1496, part1496_1517]
  all_goals rfl

private theorem part1517_1537 : positions 1517 1537 = [] := by decide +kernel

private theorem part1537_1558 : positions 1537 1558 = [1548] := by decide +kernel

private theorem part1517_1558 : positions 1517 1558 = [1548] := by
  rw [split_at 1517 1537 1558 (by decide) (by decide), part1517_1537, part1537_1558]
  all_goals rfl

private theorem part1476_1558 : positions 1476 1558 = [1486,1498,1548] := by
  rw [split_at 1476 1517 1558 (by decide) (by decide), part1476_1517, part1517_1558]
  all_goals rfl

private theorem part1558_1578 : positions 1558 1578 = [1570] := by decide +kernel

private theorem part1578_1599 : positions 1578 1599 = [] := by decide +kernel

private theorem part1558_1599 : positions 1558 1599 = [1570] := by
  rw [split_at 1558 1578 1599 (by decide) (by decide), part1558_1578, part1578_1599]
  all_goals rfl

private theorem part1599_1619 : positions 1599 1619 = [1602,1608] := by decide +kernel

private theorem part1619_1640 : positions 1619 1640 = [] := by decide +kernel

private theorem part1599_1640 : positions 1599 1640 = [1602,1608] := by
  rw [split_at 1599 1619 1640 (by decide) (by decide), part1599_1619, part1619_1640]
  all_goals rfl

private theorem part1558_1640 : positions 1558 1640 = [1570,1602,1608] := by
  rw [split_at 1558 1599 1640 (by decide) (by decide), part1558_1599, part1599_1640]
  all_goals rfl

private theorem part1476_1640 : positions 1476 1640 = [1486,1498,1548,1570,1602,1608] := by
  rw [split_at 1476 1558 1640 (by decide) (by decide), part1476_1558, part1558_1640]
  all_goals rfl

private theorem part1312_1640 : positions 1312 1640 = [1398,1408,1456,1468,1486,1498,1548,1570,1602,1608] := by
  rw [split_at 1312 1476 1640 (by decide) (by decide), part1312_1476, part1476_1640]
  all_goals rfl

private theorem part1640_1660 : positions 1640 1660 = [1650] := by decide +kernel

private theorem part1660_1681 : positions 1660 1681 = [1680] := by decide +kernel

private theorem part1640_1681 : positions 1640 1681 = [1650,1680] := by
  rw [split_at 1640 1660 1681 (by decide) (by decide), part1640_1660, part1660_1681]
  all_goals rfl

private theorem part1681_1701 : positions 1681 1701 = [] := by decide +kernel

private theorem part1701_1722 : positions 1701 1722 = [] := by decide +kernel

private theorem part1681_1722 : positions 1681 1722 = [] := by
  rw [split_at 1681 1701 1722 (by decide) (by decide), part1681_1701, part1701_1722]
  all_goals rfl

private theorem part1640_1722 : positions 1640 1722 = [1650,1680] := by
  rw [split_at 1640 1681 1722 (by decide) (by decide), part1640_1681, part1681_1722]
  all_goals rfl

private theorem part1722_1742 : positions 1722 1742 = [1738] := by decide +kernel

private theorem part1742_1763 : positions 1742 1763 = [1746,1752,1756,1762] := by decide +kernel

private theorem part1722_1763 : positions 1722 1763 = [1738,1746,1752,1756,1762] := by
  rw [split_at 1722 1742 1763 (by decide) (by decide), part1722_1742, part1742_1763]
  all_goals rfl

private theorem part1763_1783 : positions 1763 1783 = [] := by decide +kernel

private theorem part1783_1804 : positions 1783 1804 = [1792,1798,1800] := by decide +kernel

private theorem part1763_1804 : positions 1763 1804 = [1792,1798,1800] := by
  rw [split_at 1763 1783 1804 (by decide) (by decide), part1763_1783, part1783_1804]
  all_goals rfl

private theorem part1722_1804 : positions 1722 1804 = [1738,1746,1752,1756,1762,1792,1798,1800] := by
  rw [split_at 1722 1763 1804 (by decide) (by decide), part1722_1763, part1763_1804]
  all_goals rfl

private theorem part1640_1804 : positions 1640 1804 = [1650,1680,1738,1746,1752,1756,1762,1792,1798,1800] := by
  rw [split_at 1640 1722 1804 (by decide) (by decide), part1640_1722, part1722_1804]
  all_goals rfl

private theorem part1804_1824 : positions 1804 1824 = [1816] := by decide +kernel

private theorem part1824_1845 : positions 1824 1845 = [1830,1840] := by decide +kernel

private theorem part1804_1845 : positions 1804 1845 = [1816,1830,1840] := by
  rw [split_at 1804 1824 1845 (by decide) (by decide), part1804_1824, part1824_1845]
  all_goals rfl

private theorem part1845_1865 : positions 1845 1865 = [] := by decide +kernel

private theorem part1865_1886 : positions 1865 1886 = [1872] := by decide +kernel

private theorem part1845_1886 : positions 1845 1886 = [1872] := by
  rw [split_at 1845 1865 1886 (by decide) (by decide), part1845_1865, part1865_1886]
  all_goals rfl

private theorem part1804_1886 : positions 1804 1886 = [1816,1830,1840,1872] := by
  rw [split_at 1804 1845 1886 (by decide) (by decide), part1804_1845, part1845_1886]
  all_goals rfl

private theorem part1886_1906 : positions 1886 1906 = [1900] := by decide +kernel

private theorem part1906_1927 : positions 1906 1927 = [] := by decide +kernel

private theorem part1886_1927 : positions 1886 1927 = [1900] := by
  rw [split_at 1886 1906 1927 (by decide) (by decide), part1886_1906, part1906_1927]
  all_goals rfl

private theorem part1927_1947 : positions 1927 1947 = [] := by decide +kernel

private theorem part1947_1968 : positions 1947 1968 = [1956] := by decide +kernel

private theorem part1927_1968 : positions 1927 1968 = [1956] := by
  rw [split_at 1927 1947 1968 (by decide) (by decide), part1927_1947, part1947_1968]
  all_goals rfl

private theorem part1886_1968 : positions 1886 1968 = [1900,1956] := by
  rw [split_at 1886 1927 1968 (by decide) (by decide), part1886_1927, part1927_1968]
  all_goals rfl

private theorem part1804_1968 : positions 1804 1968 = [1816,1830,1840,1872,1900,1956] := by
  rw [split_at 1804 1886 1968 (by decide) (by decide), part1804_1886, part1886_1968]
  all_goals rfl

private theorem part1640_1968 : positions 1640 1968 = [1650,1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,1956] := by
  rw [split_at 1640 1804 1968 (by decide) (by decide), part1640_1804, part1804_1968]
  all_goals rfl

private theorem part1312_1968 : positions 1312 1968 = [1398,1408,1456,1468,1486,1498,1548,1570,1602,1608,1650,1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,1956] := by
  rw [split_at 1312 1640 1968 (by decide) (by decide), part1312_1640, part1640_1968]
  all_goals rfl

private theorem part1968_1988 : positions 1968 1988 = [1972] := by decide +kernel

private theorem part1988_2009 : positions 1988 2009 = [] := by decide +kernel

private theorem part1968_2009 : positions 1968 2009 = [1972] := by
  rw [split_at 1968 1988 2009 (by decide) (by decide), part1968_1988, part1988_2009]
  all_goals rfl

private theorem part2009_2029 : positions 2009 2029 = [2016] := by decide +kernel

private theorem part2029_2050 : positions 2029 2050 = [2032] := by decide +kernel

private theorem part2009_2050 : positions 2009 2050 = [2016,2032] := by
  rw [split_at 2009 2029 2050 (by decide) (by decide), part2009_2029, part2029_2050]
  all_goals rfl

private theorem part1968_2050 : positions 1968 2050 = [1972,2016,2032] := by
  rw [split_at 1968 2009 2050 (by decide) (by decide), part1968_2009, part2009_2050]
  all_goals rfl

private theorem part2050_2070 : positions 2050 2070 = [2056] := by decide +kernel

private theorem part2070_2091 : positions 2070 2091 = [2070] := by decide +kernel

private theorem part2050_2091 : positions 2050 2091 = [2056,2070] := by
  rw [split_at 2050 2070 2091 (by decide) (by decide), part2050_2070, part2070_2091]
  all_goals rfl

private theorem part2091_2111 : positions 2091 2111 = [2106,2110] := by decide +kernel

private theorem part2111_2132 : positions 2111 2132 = [] := by decide +kernel

private theorem part2091_2132 : positions 2091 2132 = [2106,2110] := by
  rw [split_at 2091 2111 2132 (by decide) (by decide), part2091_2111, part2111_2132]
  all_goals rfl

private theorem part2050_2132 : positions 2050 2132 = [2056,2070,2106,2110] := by
  rw [split_at 2050 2091 2132 (by decide) (by decide), part2050_2091, part2091_2132]
  all_goals rfl

private theorem part1968_2132 : positions 1968 2132 = [1972,2016,2032,2056,2070,2106,2110] := by
  rw [split_at 1968 2050 2132 (by decide) (by decide), part1968_2050, part2050_2132]
  all_goals rfl

private theorem part2132_2152 : positions 2132 2152 = [2142] := by decide +kernel

private theorem part2152_2173 : positions 2152 2173 = [2152,2158,2166,2170] := by decide +kernel

private theorem part2132_2173 : positions 2132 2173 = [2142,2152,2158,2166,2170] := by
  rw [split_at 2132 2152 2173 (by decide) (by decide), part2132_2152, part2152_2173]
  all_goals rfl

private theorem part2173_2193 : positions 2173 2193 = [2190] := by decide +kernel

private theorem part2193_2214 : positions 2193 2214 = [2196] := by decide +kernel

private theorem part2173_2214 : positions 2173 2214 = [2190,2196] := by
  rw [split_at 2173 2193 2214 (by decide) (by decide), part2173_2193, part2193_2214]
  all_goals rfl

private theorem part2132_2214 : positions 2132 2214 = [2142,2152,2158,2166,2170,2190,2196] := by
  rw [split_at 2132 2173 2214 (by decide) (by decide), part2132_2173, part2173_2214]
  all_goals rfl

private theorem part2214_2234 : positions 2214 2234 = [2232] := by decide +kernel

private theorem part2234_2255 : positions 2234 2255 = [2238,2248] := by decide +kernel

private theorem part2214_2255 : positions 2214 2255 = [2232,2238,2248] := by
  rw [split_at 2214 2234 2255 (by decide) (by decide), part2214_2234, part2234_2255]
  all_goals rfl

private theorem part2255_2275 : positions 2255 2275 = [2262] := by decide +kernel

private theorem part2275_2296 : positions 2275 2296 = [2292] := by decide +kernel

private theorem part2255_2296 : positions 2255 2296 = [2262,2292] := by
  rw [split_at 2255 2275 2296 (by decide) (by decide), part2255_2275, part2275_2296]
  all_goals rfl

private theorem part2214_2296 : positions 2214 2296 = [2232,2238,2248,2262,2292] := by
  rw [split_at 2214 2255 2296 (by decide) (by decide), part2214_2255, part2255_2296]
  all_goals rfl

private theorem part2132_2296 : positions 2132 2296 = [2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292] := by
  rw [split_at 2132 2214 2296 (by decide) (by decide), part2132_2214, part2214_2296]
  all_goals rfl

private theorem part1968_2296 : positions 1968 2296 = [1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292] := by
  rw [split_at 1968 2132 2296 (by decide) (by decide), part1968_2132, part2132_2296]
  all_goals rfl

private theorem part2296_2316 : positions 2296 2316 = [] := by decide +kernel

private theorem part2316_2337 : positions 2316 2337 = [2326] := by decide +kernel

private theorem part2296_2337 : positions 2296 2337 = [2326] := by
  rw [split_at 2296 2316 2337 (by decide) (by decide), part2296_2316, part2316_2337]
  all_goals rfl

private theorem part2337_2357 : positions 2337 2357 = [] := by decide +kernel

private theorem part2357_2378 : positions 2357 2378 = [] := by decide +kernel

private theorem part2337_2378 : positions 2337 2378 = [] := by
  rw [split_at 2337 2357 2378 (by decide) (by decide), part2337_2357, part2357_2378]
  all_goals rfl

private theorem part2296_2378 : positions 2296 2378 = [2326] := by
  rw [split_at 2296 2337 2378 (by decide) (by decide), part2296_2337, part2337_2378]
  all_goals rfl

private theorem part2378_2398 : positions 2378 2398 = [2380] := by decide +kernel

private theorem part2398_2419 : positions 2398 2419 = [2406,2418] := by decide +kernel

private theorem part2378_2419 : positions 2378 2419 = [2380,2406,2418] := by
  rw [split_at 2378 2398 2419 (by decide) (by decide), part2378_2398, part2398_2419]
  all_goals rfl

private theorem part2419_2439 : positions 2419 2439 = [] := by decide +kernel

private theorem part2439_2460 : positions 2439 2460 = [2458] := by decide +kernel

private theorem part2419_2460 : positions 2419 2460 = [2458] := by
  rw [split_at 2419 2439 2460 (by decide) (by decide), part2419_2439, part2439_2460]
  all_goals rfl

private theorem part2378_2460 : positions 2378 2460 = [2380,2406,2418,2458] := by
  rw [split_at 2378 2419 2460 (by decide) (by decide), part2378_2419, part2419_2460]
  all_goals rfl

private theorem part2296_2460 : positions 2296 2460 = [2326,2380,2406,2418,2458] := by
  rw [split_at 2296 2378 2460 (by decide) (by decide), part2296_2378, part2378_2460]
  all_goals rfl

private theorem part2460_2480 : positions 2460 2480 = [2472] := by decide +kernel

private theorem part2480_2501 : positions 2480 2501 = [] := by decide +kernel

private theorem part2460_2501 : positions 2460 2501 = [2472] := by
  rw [split_at 2460 2480 2501 (by decide) (by decide), part2460_2480, part2480_2501]
  all_goals rfl

private theorem part2501_2521 : positions 2501 2521 = [2506,2512] := by decide +kernel

private theorem part2521_2542 : positions 2521 2542 = [] := by decide +kernel

private theorem part2501_2542 : positions 2501 2542 = [2506,2512] := by
  rw [split_at 2501 2521 2542 (by decide) (by decide), part2501_2521, part2521_2542]
  all_goals rfl

private theorem part2460_2542 : positions 2460 2542 = [2472,2506,2512] := by
  rw [split_at 2460 2501 2542 (by decide) (by decide), part2460_2501, part2501_2542]
  all_goals rfl

private theorem part2542_2562 : positions 2542 2562 = [2548] := by decide +kernel

private theorem part2562_2583 : positions 2562 2583 = [] := by decide +kernel

private theorem part2542_2583 : positions 2542 2583 = [2548] := by
  rw [split_at 2542 2562 2583 (by decide) (by decide), part2542_2562, part2562_2583]
  all_goals rfl

private theorem part2583_2603 : positions 2583 2603 = [2586] := by decide +kernel

private theorem part2603_2624 : positions 2603 2624 = [] := by decide +kernel

private theorem part2583_2624 : positions 2583 2624 = [2586] := by
  rw [split_at 2583 2603 2624 (by decide) (by decide), part2583_2603, part2603_2624]
  all_goals rfl

private theorem part2542_2624 : positions 2542 2624 = [2548,2586] := by
  rw [split_at 2542 2583 2624 (by decide) (by decide), part2542_2583, part2583_2624]
  all_goals rfl

private theorem part2460_2624 : positions 2460 2624 = [2472,2506,2512,2548,2586] := by
  rw [split_at 2460 2542 2624 (by decide) (by decide), part2460_2542, part2542_2624]
  all_goals rfl

private theorem part2296_2624 : positions 2296 2624 = [2326,2380,2406,2418,2458,2472,2506,2512,2548,2586] := by
  rw [split_at 2296 2460 2624 (by decide) (by decide), part2296_2460, part2460_2624]
  all_goals rfl

private theorem part1968_2624 : positions 1968 2624 = [1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292,2326,2380,2406,2418,2458,2472,2506,2512,2548,2586] := by
  rw [split_at 1968 2296 2624 (by decide) (by decide), part1968_2296, part2296_2624]
  all_goals rfl

private theorem part1312_2624 : positions 1312 2624 = [1398,1408,1456,1468,1486,1498,1548,1570,1602,1608,1650,1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,1956,1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292,2326,2380,2406,2418,2458,2472,2506,2512,2548,2586] := by
  rw [split_at 1312 1968 2624 (by decide) (by decide), part1312_1968, part1968_2624]
  all_goals rfl

private theorem part1_2624 : positions 1 2624 = [112,118,126,198,262,286,346,370,406,430,442,456,502,532,562,582,598,652,672,780,828,838,870,882,888,912,940,1000,1002,1060,1066,1098,1108,1126,1218,1246,1398,1408,1456,1468,1486,1498,1548,1570,1602,1608,1650,1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,1956,1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292,2326,2380,2406,2418,2458,2472,2506,2512,2548,2586] := by
  rw [split_at 1 1312 2624 (by decide) (by decide), part1_1312, part1312_2624]
  all_goals rfl

private theorem part2624_2644 : positions 2624 2644 = [] := by decide +kernel

private theorem part2644_2665 : positions 2644 2665 = [2656] := by decide +kernel

private theorem part2624_2665 : positions 2624 2665 = [2656] := by
  rw [split_at 2624 2644 2665 (by decide) (by decide), part2624_2644, part2644_2665]
  all_goals rfl

private theorem part2665_2685 : positions 2665 2685 = [] := by decide +kernel

private theorem part2685_2706 : positions 2685 2706 = [2700] := by decide +kernel

private theorem part2665_2706 : positions 2665 2706 = [2700] := by
  rw [split_at 2665 2685 2706 (by decide) (by decide), part2665_2685, part2685_2706]
  all_goals rfl

private theorem part2624_2706 : positions 2624 2706 = [2656,2700] := by
  rw [split_at 2624 2665 2706 (by decide) (by decide), part2624_2665, part2665_2706]
  all_goals rfl

private theorem part2706_2726 : positions 2706 2726 = [] := by decide +kernel

private theorem part2726_2747 : positions 2726 2747 = [2746] := by decide +kernel

private theorem part2706_2747 : positions 2706 2747 = [2746] := by
  rw [split_at 2706 2726 2747 (by decide) (by decide), part2706_2726, part2726_2747]
  all_goals rfl

private theorem part2747_2767 : positions 2747 2767 = [] := by decide +kernel

private theorem part2767_2788 : positions 2767 2788 = [] := by decide +kernel

private theorem part2747_2788 : positions 2747 2788 = [] := by
  rw [split_at 2747 2767 2788 (by decide) (by decide), part2747_2767, part2767_2788]
  all_goals rfl

private theorem part2706_2788 : positions 2706 2788 = [2746] := by
  rw [split_at 2706 2747 2788 (by decide) (by decide), part2706_2747, part2747_2788]
  all_goals rfl

private theorem part2624_2788 : positions 2624 2788 = [2656,2700,2746] := by
  rw [split_at 2624 2706 2788 (by decide) (by decide), part2624_2706, part2706_2788]
  all_goals rfl

private theorem part2788_2808 : positions 2788 2808 = [] := by decide +kernel

private theorem part2808_2829 : positions 2808 2829 = [] := by decide +kernel

private theorem part2788_2829 : positions 2788 2829 = [] := by
  rw [split_at 2788 2808 2829 (by decide) (by decide), part2788_2808, part2808_2829]
  all_goals rfl

private theorem part2829_2849 : positions 2829 2849 = [] := by decide +kernel

private theorem part2849_2870 : positions 2849 2870 = [] := by decide +kernel

private theorem part2829_2870 : positions 2829 2870 = [] := by
  rw [split_at 2829 2849 2870 (by decide) (by decide), part2829_2849, part2849_2870]
  all_goals rfl

private theorem part2788_2870 : positions 2788 2870 = [] := by
  rw [split_at 2788 2829 2870 (by decide) (by decide), part2788_2829, part2829_2870]
  all_goals rfl

private theorem part2870_2890 : positions 2870 2890 = [] := by decide +kernel

private theorem part2890_2911 : positions 2890 2911 = [2890] := by decide +kernel

private theorem part2870_2911 : positions 2870 2911 = [2890] := by
  rw [split_at 2870 2890 2911 (by decide) (by decide), part2870_2890, part2890_2911]
  all_goals rfl

private theorem part2911_2931 : positions 2911 2931 = [] := by decide +kernel

private theorem part2931_2952 : positions 2931 2952 = [2938,2940] := by decide +kernel

private theorem part2911_2952 : positions 2911 2952 = [2938,2940] := by
  rw [split_at 2911 2931 2952 (by decide) (by decide), part2911_2931, part2931_2952]
  all_goals rfl

private theorem part2870_2952 : positions 2870 2952 = [2890,2938,2940] := by
  rw [split_at 2870 2911 2952 (by decide) (by decide), part2870_2911, part2911_2952]
  all_goals rfl

private theorem part2788_2952 : positions 2788 2952 = [2890,2938,2940] := by
  rw [split_at 2788 2870 2952 (by decide) (by decide), part2788_2870, part2870_2952]
  all_goals rfl

private theorem part2624_2952 : positions 2624 2952 = [2656,2700,2746,2890,2938,2940] := by
  rw [split_at 2624 2788 2952 (by decide) (by decide), part2624_2788, part2788_2952]
  all_goals rfl

private theorem part2952_2972 : positions 2952 2972 = [2970] := by decide +kernel

private theorem part2972_2993 : positions 2972 2993 = [2988,2992] := by decide +kernel

private theorem part2952_2993 : positions 2952 2993 = [2970,2988,2992] := by
  rw [split_at 2952 2972 2993 (by decide) (by decide), part2952_2972, part2972_2993]
  all_goals rfl

private theorem part2993_3013 : positions 2993 3013 = [] := by decide +kernel

private theorem part3013_3034 : positions 3013 3034 = [3016,3018,3022,3030] := by decide +kernel

private theorem part2993_3034 : positions 2993 3034 = [3016,3018,3022,3030] := by
  rw [split_at 2993 3013 3034 (by decide) (by decide), part2993_3013, part3013_3034]
  all_goals rfl

private theorem part2952_3034 : positions 2952 3034 = [2970,2988,2992,3016,3018,3022,3030] := by
  rw [split_at 2952 2993 3034 (by decide) (by decide), part2952_2993, part2993_3034]
  all_goals rfl

private theorem part3034_3054 : positions 3034 3054 = [] := by decide +kernel

private theorem part3054_3075 : positions 3054 3075 = [] := by decide +kernel

private theorem part3034_3075 : positions 3034 3075 = [] := by
  rw [split_at 3034 3054 3075 (by decide) (by decide), part3034_3054, part3054_3075]
  all_goals rfl

private theorem part3075_3095 : positions 3075 3095 = [3078,3090] := by decide +kernel

private theorem part3095_3116 : positions 3095 3116 = [3096,3106] := by decide +kernel

private theorem part3075_3116 : positions 3075 3116 = [3078,3090,3096,3106] := by
  rw [split_at 3075 3095 3116 (by decide) (by decide), part3075_3095, part3095_3116]
  all_goals rfl

private theorem part3034_3116 : positions 3034 3116 = [3078,3090,3096,3106] := by
  rw [split_at 3034 3075 3116 (by decide) (by decide), part3034_3075, part3075_3116]
  all_goals rfl

private theorem part2952_3116 : positions 2952 3116 = [2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106] := by
  rw [split_at 2952 3034 3116 (by decide) (by decide), part2952_3034, part3034_3116]
  all_goals rfl

private theorem part3116_3136 : positions 3116 3136 = [3120] := by decide +kernel

private theorem part3136_3157 : positions 3136 3157 = [] := by decide +kernel

private theorem part3116_3157 : positions 3116 3157 = [3120] := by
  rw [split_at 3116 3136 3157 (by decide) (by decide), part3116_3136, part3136_3157]
  all_goals rfl

private theorem part3157_3177 : positions 3157 3177 = [] := by decide +kernel

private theorem part3177_3198 : positions 3177 3198 = [3192] := by decide +kernel

private theorem part3157_3198 : positions 3157 3198 = [3192] := by
  rw [split_at 3157 3177 3198 (by decide) (by decide), part3157_3177, part3177_3198]
  all_goals rfl

private theorem part3116_3198 : positions 3116 3198 = [3120,3192] := by
  rw [split_at 3116 3157 3198 (by decide) (by decide), part3116_3157, part3157_3198]
  all_goals rfl

private theorem part3198_3218 : positions 3198 3218 = [3208] := by decide +kernel

private theorem part3218_3239 : positions 3218 3239 = [3222] := by decide +kernel

private theorem part3198_3239 : positions 3198 3239 = [3208,3222] := by
  rw [split_at 3198 3218 3239 (by decide) (by decide), part3198_3218, part3218_3239]
  all_goals rfl

private theorem part3239_3259 : positions 3239 3259 = [3250] := by decide +kernel

private theorem part3259_3280 : positions 3259 3280 = [] := by decide +kernel

private theorem part3239_3280 : positions 3239 3280 = [3250] := by
  rw [split_at 3239 3259 3280 (by decide) (by decide), part3239_3259, part3259_3280]
  all_goals rfl

private theorem part3198_3280 : positions 3198 3280 = [3208,3222,3250] := by
  rw [split_at 3198 3239 3280 (by decide) (by decide), part3198_3239, part3239_3280]
  all_goals rfl

private theorem part3116_3280 : positions 3116 3280 = [3120,3192,3208,3222,3250] := by
  rw [split_at 3116 3198 3280 (by decide) (by decide), part3116_3198, part3198_3280]
  all_goals rfl

private theorem part2952_3280 : positions 2952 3280 = [2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106,3120,3192,3208,3222,3250] := by
  rw [split_at 2952 3116 3280 (by decide) (by decide), part2952_3116, part3116_3280]
  all_goals rfl

private theorem part2624_3280 : positions 2624 3280 = [2656,2700,2746,2890,2938,2940,2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106,3120,3192,3208,3222,3250] := by
  rw [split_at 2624 2952 3280 (by decide) (by decide), part2624_2952, part2952_3280]
  all_goals rfl

private theorem part3280_3300 : positions 3280 3300 = [3292] := by decide +kernel

private theorem part3300_3321 : positions 3300 3321 = [3312] := by decide +kernel

private theorem part3280_3321 : positions 3280 3321 = [3292,3312] := by
  rw [split_at 3280 3300 3321 (by decide) (by decide), part3280_3300, part3300_3321]
  all_goals rfl

private theorem part3321_3341 : positions 3321 3341 = [3330] := by decide +kernel

private theorem part3341_3362 : positions 3341 3362 = [3360] := by decide +kernel

private theorem part3321_3362 : positions 3321 3362 = [3330,3360] := by
  rw [split_at 3321 3341 3362 (by decide) (by decide), part3321_3341, part3341_3362]
  all_goals rfl

private theorem part3280_3362 : positions 3280 3362 = [3292,3312,3330,3360] := by
  rw [split_at 3280 3321 3362 (by decide) (by decide), part3280_3321, part3321_3362]
  all_goals rfl

private theorem part3362_3382 : positions 3362 3382 = [] := by decide +kernel

private theorem part3382_3403 : positions 3382 3403 = [3388] := by decide +kernel

private theorem part3362_3403 : positions 3362 3403 = [3388] := by
  rw [split_at 3362 3382 3403 (by decide) (by decide), part3362_3382, part3382_3403]
  all_goals rfl

private theorem part3403_3423 : positions 3403 3423 = [] := by decide +kernel

private theorem part3423_3444 : positions 3423 3444 = [3426,3436] := by decide +kernel

private theorem part3403_3444 : positions 3403 3444 = [3426,3436] := by
  rw [split_at 3403 3423 3444 (by decide) (by decide), part3403_3423, part3423_3444]
  all_goals rfl

private theorem part3362_3444 : positions 3362 3444 = [3388,3426,3436] := by
  rw [split_at 3362 3403 3444 (by decide) (by decide), part3362_3403, part3403_3444]
  all_goals rfl

private theorem part3280_3444 : positions 3280 3444 = [3292,3312,3330,3360,3388,3426,3436] := by
  rw [split_at 3280 3362 3444 (by decide) (by decide), part3280_3362, part3362_3444]
  all_goals rfl

private theorem part3444_3464 : positions 3444 3464 = [] := by decide +kernel

private theorem part3464_3485 : positions 3464 3485 = [3468] := by decide +kernel

private theorem part3444_3485 : positions 3444 3485 = [3468] := by
  rw [split_at 3444 3464 3485 (by decide) (by decide), part3444_3464, part3464_3485]
  all_goals rfl

private theorem part3485_3505 : positions 3485 3505 = [3486] := by decide +kernel

private theorem part3505_3526 : positions 3505 3526 = [3516] := by decide +kernel

private theorem part3485_3526 : positions 3485 3526 = [3486,3516] := by
  rw [split_at 3485 3505 3526 (by decide) (by decide), part3485_3505, part3505_3526]
  all_goals rfl

private theorem part3444_3526 : positions 3444 3526 = [3468,3486,3516] := by
  rw [split_at 3444 3485 3526 (by decide) (by decide), part3444_3485, part3485_3526]
  all_goals rfl

private theorem part3526_3546 : positions 3526 3546 = [3538,3540] := by decide +kernel

private theorem part3546_3567 : positions 3546 3567 = [3550,3558] := by decide +kernel

private theorem part3526_3567 : positions 3526 3567 = [3538,3540,3550,3558] := by
  rw [split_at 3526 3546 3567 (by decide) (by decide), part3526_3546, part3546_3567]
  all_goals rfl

private theorem part3567_3587 : positions 3567 3587 = [3586] := by decide +kernel

private theorem part3587_3608 : positions 3587 3608 = [] := by decide +kernel

private theorem part3567_3608 : positions 3567 3608 = [3586] := by
  rw [split_at 3567 3587 3608 (by decide) (by decide), part3567_3587, part3587_3608]
  all_goals rfl

private theorem part3526_3608 : positions 3526 3608 = [3538,3540,3550,3558,3586] := by
  rw [split_at 3526 3567 3608 (by decide) (by decide), part3526_3567, part3567_3608]
  all_goals rfl

private theorem part3444_3608 : positions 3444 3608 = [3468,3486,3516,3538,3540,3550,3558,3586] := by
  rw [split_at 3444 3526 3608 (by decide) (by decide), part3444_3526, part3526_3608]
  all_goals rfl

private theorem part3280_3608 : positions 3280 3608 = [3292,3312,3330,3360,3388,3426,3436,3468,3486,3516,3538,3540,3550,3558,3586] := by
  rw [split_at 3280 3444 3608 (by decide) (by decide), part3280_3444, part3444_3608]
  all_goals rfl

private theorem part3608_3628 : positions 3608 3628 = [] := by decide +kernel

private theorem part3628_3649 : positions 3628 3649 = [] := by decide +kernel

private theorem part3608_3649 : positions 3608 3649 = [] := by
  rw [split_at 3608 3628 3649 (by decide) (by decide), part3608_3628, part3628_3649]
  all_goals rfl

private theorem part3649_3669 : positions 3649 3669 = [3652] := by decide +kernel

private theorem part3669_3690 : positions 3669 3690 = [] := by decide +kernel

private theorem part3649_3690 : positions 3649 3690 = [3652] := by
  rw [split_at 3649 3669 3690 (by decide) (by decide), part3649_3669, part3669_3690]
  all_goals rfl

private theorem part3608_3690 : positions 3608 3690 = [3652] := by
  rw [split_at 3608 3649 3690 (by decide) (by decide), part3608_3649, part3649_3690]
  all_goals rfl

private theorem part3690_3710 : positions 3690 3710 = [3690] := by decide +kernel

private theorem part3710_3731 : positions 3710 3731 = [3712] := by decide +kernel

private theorem part3690_3731 : positions 3690 3731 = [3690,3712] := by
  rw [split_at 3690 3710 3731 (by decide) (by decide), part3690_3710, part3710_3731]
  all_goals rfl

private theorem part3731_3751 : positions 3731 3751 = [] := by decide +kernel

private theorem part3751_3772 : positions 3751 3772 = [] := by decide +kernel

private theorem part3731_3772 : positions 3731 3772 = [] := by
  rw [split_at 3731 3751 3772 (by decide) (by decide), part3731_3751, part3751_3772]
  all_goals rfl

private theorem part3690_3772 : positions 3690 3772 = [3690,3712] := by
  rw [split_at 3690 3731 3772 (by decide) (by decide), part3690_3731, part3731_3772]
  all_goals rfl

private theorem part3608_3772 : positions 3608 3772 = [3652,3690,3712] := by
  rw [split_at 3608 3690 3772 (by decide) (by decide), part3608_3690, part3690_3772]
  all_goals rfl

private theorem part3772_3792 : positions 3772 3792 = [3772] := by decide +kernel

private theorem part3792_3813 : positions 3792 3813 = [3792] := by decide +kernel

private theorem part3772_3813 : positions 3772 3813 = [3772,3792] := by
  rw [split_at 3772 3792 3813 (by decide) (by decide), part3772_3792, part3792_3813]
  all_goals rfl

private theorem part3813_3833 : positions 3813 3833 = [3828] := by decide +kernel

private theorem part3833_3854 : positions 3833 3854 = [] := by decide +kernel

private theorem part3813_3854 : positions 3813 3854 = [3828] := by
  rw [split_at 3813 3833 3854 (by decide) (by decide), part3813_3833, part3833_3854]
  all_goals rfl

private theorem part3772_3854 : positions 3772 3854 = [3772,3792,3828] := by
  rw [split_at 3772 3813 3854 (by decide) (by decide), part3772_3813, part3813_3854]
  all_goals rfl

private theorem part3854_3874 : positions 3854 3874 = [] := by decide +kernel

private theorem part3874_3895 : positions 3874 3895 = [3880] := by decide +kernel

private theorem part3854_3895 : positions 3854 3895 = [3880] := by
  rw [split_at 3854 3874 3895 (by decide) (by decide), part3854_3874, part3874_3895]
  all_goals rfl

private theorem part3895_3915 : positions 3895 3915 = [3906,3912] := by decide +kernel

private theorem part3915_3936 : positions 3915 3936 = [3930] := by decide +kernel

private theorem part3895_3936 : positions 3895 3936 = [3906,3912,3930] := by
  rw [split_at 3895 3915 3936 (by decide) (by decide), part3895_3915, part3915_3936]
  all_goals rfl

private theorem part3854_3936 : positions 3854 3936 = [3880,3906,3912,3930] := by
  rw [split_at 3854 3895 3936 (by decide) (by decide), part3854_3895, part3895_3936]
  all_goals rfl

private theorem part3772_3936 : positions 3772 3936 = [3772,3792,3828,3880,3906,3912,3930] := by
  rw [split_at 3772 3854 3936 (by decide) (by decide), part3772_3854, part3854_3936]
  all_goals rfl

private theorem part3608_3936 : positions 3608 3936 = [3652,3690,3712,3772,3792,3828,3880,3906,3912,3930] := by
  rw [split_at 3608 3772 3936 (by decide) (by decide), part3608_3772, part3772_3936]
  all_goals rfl

private theorem part3280_3936 : positions 3280 3936 = [3292,3312,3330,3360,3388,3426,3436,3468,3486,3516,3538,3540,3550,3558,3586,3652,3690,3712,3772,3792,3828,3880,3906,3912,3930] := by
  rw [split_at 3280 3608 3936 (by decide) (by decide), part3280_3608, part3608_3936]
  all_goals rfl

private theorem part2624_3936 : positions 2624 3936 = [2656,2700,2746,2890,2938,2940,2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106,3120,3192,3208,3222,3250,3292,3312,3330,3360,3388,3426,3436,3468,3486,3516,3538,3540,3550,3558,3586,3652,3690,3712,3772,3792,3828,3880,3906,3912,3930] := by
  rw [split_at 2624 3280 3936 (by decide) (by decide), part2624_3280, part3280_3936]
  all_goals rfl

private theorem part3936_3956 : positions 3936 3956 = [3940,3948] := by decide +kernel

private theorem part3956_3977 : positions 3956 3977 = [3976] := by decide +kernel

private theorem part3936_3977 : positions 3936 3977 = [3940,3948,3976] := by
  rw [split_at 3936 3956 3977 (by decide) (by decide), part3936_3956, part3956_3977]
  all_goals rfl

private theorem part3977_3997 : positions 3977 3997 = [3982] := by decide +kernel

private theorem part3997_4018 : positions 3997 4018 = [] := by decide +kernel

private theorem part3977_4018 : positions 3977 4018 = [3982] := by
  rw [split_at 3977 3997 4018 (by decide) (by decide), part3977_3997, part3997_4018]
  all_goals rfl

private theorem part3936_4018 : positions 3936 4018 = [3940,3948,3976,3982] := by
  rw [split_at 3936 3977 4018 (by decide) (by decide), part3936_3977, part3977_4018]
  all_goals rfl

private theorem part4018_4038 : positions 4018 4038 = [4018,4026] := by decide +kernel

private theorem part4038_4059 : positions 4038 4059 = [4038] := by decide +kernel

private theorem part4018_4059 : positions 4018 4059 = [4018,4026,4038] := by
  rw [split_at 4018 4038 4059 (by decide) (by decide), part4018_4038, part4038_4059]
  all_goals rfl

private theorem part4059_4079 : positions 4059 4079 = [4062,4066] := by decide +kernel

private theorem part4079_4100 : positions 4079 4100 = [4096] := by decide +kernel

private theorem part4059_4100 : positions 4059 4100 = [4062,4066,4096] := by
  rw [split_at 4059 4079 4100 (by decide) (by decide), part4059_4079, part4079_4100]
  all_goals rfl

private theorem part4018_4100 : positions 4018 4100 = [4018,4026,4038,4062,4066,4096] := by
  rw [split_at 4018 4059 4100 (by decide) (by decide), part4018_4059, part4059_4100]
  all_goals rfl

private theorem part3936_4100 : positions 3936 4100 = [3940,3948,3976,3982,4018,4026,4038,4062,4066,4096] := by
  rw [split_at 3936 4018 4100 (by decide) (by decide), part3936_4018, part4018_4100]
  all_goals rfl

private theorem part4100_4120 : positions 4100 4120 = [] := by decide +kernel

private theorem part4120_4141 : positions 4120 4141 = [4132] := by decide +kernel

private theorem part4100_4141 : positions 4100 4141 = [4132] := by
  rw [split_at 4100 4120 4141 (by decide) (by decide), part4100_4120, part4120_4141]
  all_goals rfl

private theorem part4141_4161 : positions 4141 4161 = [4150] := by decide +kernel

private theorem part4161_4182 : positions 4161 4182 = [4170] := by decide +kernel

private theorem part4141_4182 : positions 4141 4182 = [4150,4170] := by
  rw [split_at 4141 4161 4182 (by decide) (by decide), part4141_4161, part4161_4182]
  all_goals rfl

private theorem part4100_4182 : positions 4100 4182 = [4132,4150,4170] := by
  rw [split_at 4100 4141 4182 (by decide) (by decide), part4100_4141, part4141_4182]
  all_goals rfl

private theorem part4182_4202 : positions 4182 4202 = [4192] := by decide +kernel

private theorem part4202_4223 : positions 4202 4223 = [] := by decide +kernel

private theorem part4182_4223 : positions 4182 4223 = [4192] := by
  rw [split_at 4182 4202 4223 (by decide) (by decide), part4182_4202, part4202_4223]
  all_goals rfl

private theorem part4223_4243 : positions 4223 4243 = [] := by decide +kernel

private theorem part4243_4264 : positions 4243 4264 = [] := by decide +kernel

private theorem part4223_4264 : positions 4223 4264 = [] := by
  rw [split_at 4223 4243 4264 (by decide) (by decide), part4223_4243, part4243_4264]
  all_goals rfl

private theorem part4182_4264 : positions 4182 4264 = [4192] := by
  rw [split_at 4182 4223 4264 (by decide) (by decide), part4182_4223, part4223_4264]
  all_goals rfl

private theorem part4100_4264 : positions 4100 4264 = [4132,4150,4170,4192] := by
  rw [split_at 4100 4182 4264 (by decide) (by decide), part4100_4182, part4182_4264]
  all_goals rfl

private theorem part3936_4264 : positions 3936 4264 = [3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,4132,4150,4170,4192] := by
  rw [split_at 3936 4100 4264 (by decide) (by decide), part3936_4100, part4100_4264]
  all_goals rfl

private theorem part4264_4284 : positions 4264 4284 = [4266,4270] := by decide +kernel

private theorem part4284_4305 : positions 4284 4305 = [] := by decide +kernel

private theorem part4264_4305 : positions 4264 4305 = [4266,4270] := by
  rw [split_at 4264 4284 4305 (by decide) (by decide), part4264_4284, part4284_4305]
  all_goals rfl

private theorem part4305_4325 : positions 4305 4325 = [] := by decide +kernel

private theorem part4325_4346 : positions 4325 4346 = [4332] := by decide +kernel

private theorem part4305_4346 : positions 4305 4346 = [4332] := by
  rw [split_at 4305 4325 4346 (by decide) (by decide), part4305_4325, part4325_4346]
  all_goals rfl

private theorem part4264_4346 : positions 4264 4346 = [4266,4270,4332] := by
  rw [split_at 4264 4305 4346 (by decide) (by decide), part4264_4305, part4305_4346]
  all_goals rfl

private theorem part4346_4366 : positions 4346 4366 = [] := by decide +kernel

private theorem part4366_4387 : positions 4366 4387 = [] := by decide +kernel

private theorem part4346_4387 : positions 4346 4387 = [] := by
  rw [split_at 4346 4366 4387 (by decide) (by decide), part4346_4366, part4366_4387]
  all_goals rfl

private theorem part4387_4407 : positions 4387 4407 = [4396,4402] := by decide +kernel

private theorem part4407_4428 : positions 4407 4428 = [4408] := by decide +kernel

private theorem part4387_4428 : positions 4387 4428 = [4396,4402,4408] := by
  rw [split_at 4387 4407 4428 (by decide) (by decide), part4387_4407, part4407_4428]
  all_goals rfl

private theorem part4346_4428 : positions 4346 4428 = [4396,4402,4408] := by
  rw [split_at 4346 4387 4428 (by decide) (by decide), part4346_4387, part4387_4428]
  all_goals rfl

private theorem part4264_4428 : positions 4264 4428 = [4266,4270,4332,4396,4402,4408] := by
  rw [split_at 4264 4346 4428 (by decide) (by decide), part4264_4346, part4346_4428]
  all_goals rfl

private theorem part4428_4448 : positions 4428 4448 = [4432,4440] := by decide +kernel

private theorem part4448_4469 : positions 4448 4469 = [] := by decide +kernel

private theorem part4428_4469 : positions 4428 4469 = [4432,4440] := by
  rw [split_at 4428 4448 4469 (by decide) (by decide), part4428_4448, part4448_4469]
  all_goals rfl

private theorem part4469_4489 : positions 4469 4489 = [] := by decide +kernel

private theorem part4489_4510 : positions 4489 4510 = [] := by decide +kernel

private theorem part4469_4510 : positions 4469 4510 = [] := by
  rw [split_at 4469 4489 4510 (by decide) (by decide), part4469_4489, part4489_4510]
  all_goals rfl

private theorem part4428_4510 : positions 4428 4510 = [4432,4440] := by
  rw [split_at 4428 4469 4510 (by decide) (by decide), part4428_4469, part4469_4510]
  all_goals rfl

private theorem part4510_4530 : positions 4510 4530 = [] := by decide +kernel

private theorem part4530_4551 : positions 4530 4551 = [] := by decide +kernel

private theorem part4510_4551 : positions 4510 4551 = [] := by
  rw [split_at 4510 4530 4551 (by decide) (by decide), part4510_4530, part4530_4551]
  all_goals rfl

private theorem part4551_4571 : positions 4551 4571 = [] := by decide +kernel

private theorem part4571_4592 : positions 4571 4592 = [] := by decide +kernel

private theorem part4551_4592 : positions 4551 4592 = [] := by
  rw [split_at 4551 4571 4592 (by decide) (by decide), part4551_4571, part4571_4592]
  all_goals rfl

private theorem part4510_4592 : positions 4510 4592 = [] := by
  rw [split_at 4510 4551 4592 (by decide) (by decide), part4510_4551, part4551_4592]
  all_goals rfl

private theorem part4428_4592 : positions 4428 4592 = [4432,4440] := by
  rw [split_at 4428 4510 4592 (by decide) (by decide), part4428_4510, part4510_4592]
  all_goals rfl

private theorem part4264_4592 : positions 4264 4592 = [4266,4270,4332,4396,4402,4408,4432,4440] := by
  rw [split_at 4264 4428 4592 (by decide) (by decide), part4264_4428, part4428_4592]
  all_goals rfl

private theorem part3936_4592 : positions 3936 4592 = [3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,4132,4150,4170,4192,4266,4270,4332,4396,4402,4408,4432,4440] := by
  rw [split_at 3936 4264 4592 (by decide) (by decide), part3936_4264, part4264_4592]
  all_goals rfl

private theorem part4592_4612 : positions 4592 4612 = [] := by decide +kernel

private theorem part4612_4633 : positions 4612 4633 = [] := by decide +kernel

private theorem part4592_4633 : positions 4592 4633 = [] := by
  rw [split_at 4592 4612 4633 (by decide) (by decide), part4592_4612, part4612_4633]
  all_goals rfl

private theorem part4633_4653 : positions 4633 4653 = [] := by decide +kernel

private theorem part4653_4674 : positions 4653 4674 = [] := by decide +kernel

private theorem part4633_4674 : positions 4633 4674 = [] := by
  rw [split_at 4633 4653 4674 (by decide) (by decide), part4633_4653, part4653_4674]
  all_goals rfl

private theorem part4592_4674 : positions 4592 4674 = [] := by
  rw [split_at 4592 4633 4674 (by decide) (by decide), part4592_4633, part4633_4674]
  all_goals rfl

private theorem part4674_4694 : positions 4674 4694 = [4686] := by decide +kernel

private theorem part4694_4715 : positions 4694 4715 = [4702] := by decide +kernel

private theorem part4674_4715 : positions 4674 4715 = [4686,4702] := by
  rw [split_at 4674 4694 4715 (by decide) (by decide), part4674_4694, part4694_4715]
  all_goals rfl

private theorem part4715_4735 : positions 4715 4735 = [4726] := by decide +kernel

private theorem part4735_4756 : positions 4735 4756 = [4752] := by decide +kernel

private theorem part4715_4756 : positions 4715 4756 = [4726,4752] := by
  rw [split_at 4715 4735 4756 (by decide) (by decide), part4715_4735, part4735_4756]
  all_goals rfl

private theorem part4674_4756 : positions 4674 4756 = [4686,4702,4726,4752] := by
  rw [split_at 4674 4715 4756 (by decide) (by decide), part4674_4715, part4715_4756]
  all_goals rfl

private theorem part4592_4756 : positions 4592 4756 = [4686,4702,4726,4752] := by
  rw [split_at 4592 4674 4756 (by decide) (by decide), part4592_4674, part4674_4756]
  all_goals rfl

private theorem part4756_4776 : positions 4756 4776 = [4770] := by decide +kernel

private theorem part4776_4797 : positions 4776 4797 = [] := by decide +kernel

private theorem part4756_4797 : positions 4756 4797 = [4770] := by
  rw [split_at 4756 4776 4797 (by decide) (by decide), part4756_4776, part4776_4797]
  all_goals rfl

private theorem part4797_4817 : positions 4797 4817 = [] := by decide +kernel

private theorem part4817_4838 : positions 4817 4838 = [4830] := by decide +kernel

private theorem part4797_4838 : positions 4797 4838 = [4830] := by
  rw [split_at 4797 4817 4838 (by decide) (by decide), part4797_4817, part4817_4838]
  all_goals rfl

private theorem part4756_4838 : positions 4756 4838 = [4770,4830] := by
  rw [split_at 4756 4797 4838 (by decide) (by decide), part4756_4797, part4797_4838]
  all_goals rfl

private theorem part4838_4858 : positions 4838 4858 = [] := by decide +kernel

private theorem part4858_4879 : positions 4858 4879 = [4860,4872] := by decide +kernel

private theorem part4838_4879 : positions 4838 4879 = [4860,4872] := by
  rw [split_at 4838 4858 4879 (by decide) (by decide), part4838_4858, part4858_4879]
  all_goals rfl

private theorem part4879_4899 : positions 4879 4899 = [] := by decide +kernel

private theorem part4899_4920 : positions 4899 4920 = [4900] := by decide +kernel

private theorem part4879_4920 : positions 4879 4920 = [4900] := by
  rw [split_at 4879 4899 4920 (by decide) (by decide), part4879_4899, part4899_4920]
  all_goals rfl

private theorem part4838_4920 : positions 4838 4920 = [4860,4872,4900] := by
  rw [split_at 4838 4879 4920 (by decide) (by decide), part4838_4879, part4879_4920]
  all_goals rfl

private theorem part4756_4920 : positions 4756 4920 = [4770,4830,4860,4872,4900] := by
  rw [split_at 4756 4838 4920 (by decide) (by decide), part4756_4838, part4838_4920]
  all_goals rfl

private theorem part4592_4920 : positions 4592 4920 = [4686,4702,4726,4752,4770,4830,4860,4872,4900] := by
  rw [split_at 4592 4756 4920 (by decide) (by decide), part4592_4756, part4756_4920]
  all_goals rfl

private theorem part4920_4940 : positions 4920 4940 = [] := by decide +kernel

private theorem part4940_4961 : positions 4940 4961 = [] := by decide +kernel

private theorem part4920_4961 : positions 4920 4961 = [] := by
  rw [split_at 4920 4940 4961 (by decide) (by decide), part4920_4940, part4940_4961]
  all_goals rfl

private theorem part4961_4981 : positions 4961 4981 = [] := by decide +kernel

private theorem part4981_5002 : positions 4981 5002 = [4986] := by decide +kernel

private theorem part4961_5002 : positions 4961 5002 = [4986] := by
  rw [split_at 4961 4981 5002 (by decide) (by decide), part4961_4981, part4981_5002]
  all_goals rfl

private theorem part4920_5002 : positions 4920 5002 = [4986] := by
  rw [split_at 4920 4961 5002 (by decide) (by decide), part4920_4961, part4961_5002]
  all_goals rfl

private theorem part5002_5022 : positions 5002 5022 = [] := by decide +kernel

private theorem part5022_5043 : positions 5022 5043 = [5032] := by decide +kernel

private theorem part5002_5043 : positions 5002 5043 = [5032] := by
  rw [split_at 5002 5022 5043 (by decide) (by decide), part5002_5022, part5022_5043]
  all_goals rfl

private theorem part5043_5063 : positions 5043 5063 = [] := by decide +kernel

private theorem part5063_5084 : positions 5063 5084 = [5080] := by decide +kernel

private theorem part5043_5084 : positions 5043 5084 = [5080] := by
  rw [split_at 5043 5063 5084 (by decide) (by decide), part5043_5063, part5063_5084]
  all_goals rfl

private theorem part5002_5084 : positions 5002 5084 = [5032,5080] := by
  rw [split_at 5002 5043 5084 (by decide) (by decide), part5002_5043, part5043_5084]
  all_goals rfl

private theorem part4920_5084 : positions 4920 5084 = [4986,5032,5080] := by
  rw [split_at 4920 5002 5084 (by decide) (by decide), part4920_5002, part5002_5084]
  all_goals rfl

private theorem part5084_5104 : positions 5084 5104 = [] := by decide +kernel

private theorem part5104_5125 : positions 5104 5125 = [] := by decide +kernel

private theorem part5084_5125 : positions 5084 5125 = [] := by
  rw [split_at 5084 5104 5125 (by decide) (by decide), part5084_5104, part5104_5125]
  all_goals rfl

private theorem part5125_5145 : positions 5125 5145 = [] := by decide +kernel

private theorem part5145_5166 : positions 5145 5166 = [] := by decide +kernel

private theorem part5125_5166 : positions 5125 5166 = [] := by
  rw [split_at 5125 5145 5166 (by decide) (by decide), part5125_5145, part5145_5166]
  all_goals rfl

private theorem part5084_5166 : positions 5084 5166 = [] := by
  rw [split_at 5084 5125 5166 (by decide) (by decide), part5084_5125, part5125_5166]
  all_goals rfl

private theorem part5166_5186 : positions 5166 5186 = [5178] := by decide +kernel

private theorem part5186_5207 : positions 5186 5207 = [5188,5196] := by decide +kernel

private theorem part5166_5207 : positions 5166 5207 = [5178,5188,5196] := by
  rw [split_at 5166 5186 5207 (by decide) (by decide), part5166_5186, part5186_5207]
  all_goals rfl

private theorem part5207_5227 : positions 5207 5227 = [] := by decide +kernel

private theorem part5227_5248 : positions 5227 5248 = [5232] := by decide +kernel

private theorem part5207_5248 : positions 5207 5248 = [5232] := by
  rw [split_at 5207 5227 5248 (by decide) (by decide), part5207_5227, part5227_5248]
  all_goals rfl

private theorem part5166_5248 : positions 5166 5248 = [5178,5188,5196,5232] := by
  rw [split_at 5166 5207 5248 (by decide) (by decide), part5166_5207, part5207_5248]
  all_goals rfl

private theorem part5084_5248 : positions 5084 5248 = [5178,5188,5196,5232] := by
  rw [split_at 5084 5166 5248 (by decide) (by decide), part5084_5166, part5166_5248]
  all_goals rfl

private theorem part4920_5248 : positions 4920 5248 = [4986,5032,5080,5178,5188,5196,5232] := by
  rw [split_at 4920 5084 5248 (by decide) (by decide), part4920_5084, part5084_5248]
  all_goals rfl

private theorem part4592_5248 : positions 4592 5248 = [4686,4702,4726,4752,4770,4830,4860,4872,4900,4986,5032,5080,5178,5188,5196,5232] := by
  rw [split_at 4592 4920 5248 (by decide) (by decide), part4592_4920, part4920_5248]
  all_goals rfl

private theorem part3936_5248 : positions 3936 5248 = [3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,4132,4150,4170,4192,4266,4270,4332,4396,4402,4408,4432,4440,4686,4702,4726,4752,4770,4830,4860,4872,4900,4986,5032,5080,5178,5188,5196,5232] := by
  rw [split_at 3936 4592 5248 (by decide) (by decide), part3936_4592, part4592_5248]
  all_goals rfl

private theorem part2624_5248 : positions 2624 5248 = [2656,2700,2746,2890,2938,2940,2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106,3120,3192,3208,3222,3250,3292,3312,3330,3360,3388,3426,3436,3468,3486,3516,3538,3540,3550,3558,3586,3652,3690,3712,3772,3792,3828,3880,3906,3912,3930,3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,4132,4150,4170,4192,4266,4270,4332,4396,4402,4408,4432,4440,4686,4702,4726,4752,4770,4830,4860,4872,4900,4986,5032,5080,5178,5188,5196,5232] := by
  rw [split_at 2624 3936 5248 (by decide) (by decide), part2624_3936, part3936_5248]
  all_goals rfl

private theorem part1_5248 : positions 1 5248 = [112,118,126,198,262,286,346,370,406,430,442,456,502,532,562,582,598,652,672,780,828,838,870,882,888,912,940,1000,1002,1060,1066,1098,1108,1126,1218,1246,1398,1408,1456,1468,1486,1498,1548,1570,1602,1608,1650,1680,1738,1746,1752,1756,1762,1792,1798,1800,1816,1830,1840,1872,1900,1956,1972,2016,2032,2056,2070,2106,2110,2142,2152,2158,2166,2170,2190,2196,2232,2238,2248,2262,2292,2326,2380,2406,2418,2458,2472,2506,2512,2548,2586,2656,2700,2746,2890,2938,2940,2970,2988,2992,3016,3018,3022,3030,3078,3090,3096,3106,3120,3192,3208,3222,3250,3292,3312,3330,3360,3388,3426,3436,3468,3486,3516,3538,3540,3550,3558,3586,3652,3690,3712,3772,3792,3828,3880,3906,3912,3930,3940,3948,3976,3982,4018,4026,4038,4062,4066,4096,4132,4150,4170,4192,4266,4270,4332,4396,4402,4408,4432,4440,4686,4702,4726,4752,4770,4830,4860,4872,4900,4986,5032,5080,5178,5188,5196,5232] := by
  rw [split_at 1 2624 5248 (by decide) (by decide), part1_2624, part2624_5248]
  all_goals rfl

theorem labels :
    (early.map Prod.fst).toFinset = (617:ℕ).primesLE ∧
    (late.map Prod.fst).toFinset = (1223:ℕ).primesLE \ (617:ℕ).primesLE ∧
    (early++late).all (hits origin) = true := by
  have e : early.map Prod.fst = Enumeration1223.early := by decide +kernel
  have l : late.map Prod.fst = Enumeration1223.late := by decide +kernel
  rw [e,l]
  exact ⟨Enumeration1223.early_labels,Enumeration1223.late_labels,by decide +kernel⟩

theorem exact_partition :
    survivors.length = 176 ∧ ∀ n ∈ survivors, late.countP (hits n) = 1 := by
  have h : survivors.length = 176 ∧
      survivors.all (fun n => late.countP (hits n) == 1) = true := by
    rw [survivors,part1_5248]
    decide +kernel
  exact ⟨h.1,fun n hn => eq_of_beq (List.all_eq_true.mp h.2 n hn)⟩

end Partition5247

#print axioms Partition5247.labels
#print axioms Partition5247.exact_partition
