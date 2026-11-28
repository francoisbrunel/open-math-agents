import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.List.Intervals
import Mathlib.Tactic

namespace Enumeration1223
set_option maxRecDepth 8192

private def interval (l u : ℕ) := (List.Ico l u).filter fun n => decide n.Prime
private theorem split_at (l m u : ℕ) (h : l ≤ m) (h' : m ≤ u) :
    interval l u = interval l m ++ interval m u := by
  simp only [interval,← List.filter_append,List.Ico.append_consecutive h h']

private theorem range0_9 : interval 0 9 = [2,3,5,7] := by decide +kernel

private theorem range9_19 : interval 9 19 = [11,13,17] := by decide +kernel

private theorem range0_19 : interval 0 19 = [2,3,5,7,11,13,17] := by
  rw [split_at 0 9 19 (by decide) (by decide),range0_9,range9_19]
  all_goals rfl

private theorem range19_28 : interval 19 28 = [19,23] := by decide +kernel

private theorem range28_38 : interval 28 38 = [29,31,37] := by decide +kernel

private theorem range19_38 : interval 19 38 = [19,23,29,31,37] := by
  rw [split_at 19 28 38 (by decide) (by decide),range19_28,range28_38]
  all_goals rfl

private theorem range0_38 : interval 0 38 = [2,3,5,7,11,13,17,19,23,29,31,37] := by
  rw [split_at 0 19 38 (by decide) (by decide),range0_19,range19_38]
  all_goals rfl

private theorem range38_47 : interval 38 47 = [41,43] := by decide +kernel

private theorem range47_57 : interval 47 57 = [47,53] := by decide +kernel

private theorem range38_57 : interval 38 57 = [41,43,47,53] := by
  rw [split_at 38 47 57 (by decide) (by decide),range38_47,range47_57]
  all_goals rfl

private theorem range57_67 : interval 57 67 = [59,61] := by decide +kernel

private theorem range67_77 : interval 67 77 = [67,71,73] := by decide +kernel

private theorem range57_77 : interval 57 77 = [59,61,67,71,73] := by
  rw [split_at 57 67 77 (by decide) (by decide),range57_67,range67_77]
  all_goals rfl

private theorem range38_77 : interval 38 77 = [41,43,47,53,59,61,67,71,73] := by
  rw [split_at 38 57 77 (by decide) (by decide),range38_57,range57_77]
  all_goals rfl

private theorem range0_77 : interval 0 77 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by
  rw [split_at 0 38 77 (by decide) (by decide),range0_38,range38_77]
  all_goals rfl

private theorem range77_86 : interval 77 86 = [79,83] := by decide +kernel

private theorem range86_96 : interval 86 96 = [89] := by decide +kernel

private theorem range77_96 : interval 77 96 = [79,83,89] := by
  rw [split_at 77 86 96 (by decide) (by decide),range77_86,range86_96]
  all_goals rfl

private theorem range96_105 : interval 96 105 = [97,101,103] := by decide +kernel

private theorem range105_115 : interval 105 115 = [107,109,113] := by decide +kernel

private theorem range96_115 : interval 96 115 = [97,101,103,107,109,113] := by
  rw [split_at 96 105 115 (by decide) (by decide),range96_105,range105_115]
  all_goals rfl

private theorem range77_115 : interval 77 115 = [79,83,89,97,101,103,107,109,113] := by
  rw [split_at 77 96 115 (by decide) (by decide),range77_96,range96_115]
  all_goals rfl

private theorem range115_124 : interval 115 124 = [] := by decide +kernel

private theorem range124_134 : interval 124 134 = [127,131] := by decide +kernel

private theorem range115_134 : interval 115 134 = [127,131] := by
  rw [split_at 115 124 134 (by decide) (by decide),range115_124,range124_134]
  all_goals rfl

private theorem range134_144 : interval 134 144 = [137,139] := by decide +kernel

private theorem range144_154 : interval 144 154 = [149,151] := by decide +kernel

private theorem range134_154 : interval 134 154 = [137,139,149,151] := by
  rw [split_at 134 144 154 (by decide) (by decide),range134_144,range144_154]
  all_goals rfl

private theorem range115_154 : interval 115 154 = [127,131,137,139,149,151] := by
  rw [split_at 115 134 154 (by decide) (by decide),range115_134,range134_154]
  all_goals rfl

private theorem range77_154 : interval 77 154 = [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := by
  rw [split_at 77 115 154 (by decide) (by decide),range77_115,range115_154]
  all_goals rfl

private theorem range0_154 : interval 0 154 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151] := by
  rw [split_at 0 77 154 (by decide) (by decide),range0_77,range77_154]
  all_goals rfl

private theorem range154_163 : interval 154 163 = [157] := by decide +kernel

private theorem range163_173 : interval 163 173 = [163,167] := by decide +kernel

private theorem range154_173 : interval 154 173 = [157,163,167] := by
  rw [split_at 154 163 173 (by decide) (by decide),range154_163,range163_173]
  all_goals rfl

private theorem range173_182 : interval 173 182 = [173,179,181] := by decide +kernel

private theorem range182_192 : interval 182 192 = [191] := by decide +kernel

private theorem range173_192 : interval 173 192 = [173,179,181,191] := by
  rw [split_at 173 182 192 (by decide) (by decide),range173_182,range182_192]
  all_goals rfl

private theorem range154_192 : interval 154 192 = [157,163,167,173,179,181,191] := by
  rw [split_at 154 173 192 (by decide) (by decide),range154_173,range173_192]
  all_goals rfl

private theorem range192_201 : interval 192 201 = [193,197,199] := by decide +kernel

private theorem range201_211 : interval 201 211 = [] := by decide +kernel

private theorem range192_211 : interval 192 211 = [193,197,199] := by
  rw [split_at 192 201 211 (by decide) (by decide),range192_201,range201_211]
  all_goals rfl

private theorem range211_221 : interval 211 221 = [211] := by decide +kernel

private theorem range221_231 : interval 221 231 = [223,227,229] := by decide +kernel

private theorem range211_231 : interval 211 231 = [211,223,227,229] := by
  rw [split_at 211 221 231 (by decide) (by decide),range211_221,range221_231]
  all_goals rfl

private theorem range192_231 : interval 192 231 = [193,197,199,211,223,227,229] := by
  rw [split_at 192 211 231 (by decide) (by decide),range192_211,range211_231]
  all_goals rfl

private theorem range154_231 : interval 154 231 = [157,163,167,173,179,181,191,193,197,199,211,223,227,229] := by
  rw [split_at 154 192 231 (by decide) (by decide),range154_192,range192_231]
  all_goals rfl

private theorem range231_240 : interval 231 240 = [233,239] := by decide +kernel

private theorem range240_250 : interval 240 250 = [241] := by decide +kernel

private theorem range231_250 : interval 231 250 = [233,239,241] := by
  rw [split_at 231 240 250 (by decide) (by decide),range231_240,range240_250]
  all_goals rfl

private theorem range250_260 : interval 250 260 = [251,257] := by decide +kernel

private theorem range260_270 : interval 260 270 = [263,269] := by decide +kernel

private theorem range250_270 : interval 250 270 = [251,257,263,269] := by
  rw [split_at 250 260 270 (by decide) (by decide),range250_260,range260_270]
  all_goals rfl

private theorem range231_270 : interval 231 270 = [233,239,241,251,257,263,269] := by
  rw [split_at 231 250 270 (by decide) (by decide),range231_250,range250_270]
  all_goals rfl

private theorem range270_279 : interval 270 279 = [271,277] := by decide +kernel

private theorem range279_289 : interval 279 289 = [281,283] := by decide +kernel

private theorem range270_289 : interval 270 289 = [271,277,281,283] := by
  rw [split_at 270 279 289 (by decide) (by decide),range270_279,range279_289]
  all_goals rfl

private theorem range289_299 : interval 289 299 = [293] := by decide +kernel

private theorem range299_309 : interval 299 309 = [307] := by decide +kernel

private theorem range289_309 : interval 289 309 = [293,307] := by
  rw [split_at 289 299 309 (by decide) (by decide),range289_299,range299_309]
  all_goals rfl

private theorem range270_309 : interval 270 309 = [271,277,281,283,293,307] := by
  rw [split_at 270 289 309 (by decide) (by decide),range270_289,range289_309]
  all_goals rfl

private theorem range231_309 : interval 231 309 = [233,239,241,251,257,263,269,271,277,281,283,293,307] := by
  rw [split_at 231 270 309 (by decide) (by decide),range231_270,range270_309]
  all_goals rfl

private theorem range154_309 : interval 154 309 = [157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307] := by
  rw [split_at 154 231 309 (by decide) (by decide),range154_231,range231_309]
  all_goals rfl

private theorem range0_309 : interval 0 309 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307] := by
  rw [split_at 0 154 309 (by decide) (by decide),range0_154,range154_309]
  all_goals rfl

private theorem range309_318 : interval 309 318 = [311,313,317] := by decide +kernel

private theorem range318_328 : interval 318 328 = [] := by decide +kernel

private theorem range309_328 : interval 309 328 = [311,313,317] := by
  rw [split_at 309 318 328 (by decide) (by decide),range309_318,range318_328]
  all_goals rfl

private theorem range328_337 : interval 328 337 = [331] := by decide +kernel

private theorem range337_347 : interval 337 347 = [337] := by decide +kernel

private theorem range328_347 : interval 328 347 = [331,337] := by
  rw [split_at 328 337 347 (by decide) (by decide),range328_337,range337_347]
  all_goals rfl

private theorem range309_347 : interval 309 347 = [311,313,317,331,337] := by
  rw [split_at 309 328 347 (by decide) (by decide),range309_328,range328_347]
  all_goals rfl

private theorem range347_356 : interval 347 356 = [347,349,353] := by decide +kernel

private theorem range356_366 : interval 356 366 = [359] := by decide +kernel

private theorem range347_366 : interval 347 366 = [347,349,353,359] := by
  rw [split_at 347 356 366 (by decide) (by decide),range347_356,range356_366]
  all_goals rfl

private theorem range366_376 : interval 366 376 = [367,373] := by decide +kernel

private theorem range376_386 : interval 376 386 = [379,383] := by decide +kernel

private theorem range366_386 : interval 366 386 = [367,373,379,383] := by
  rw [split_at 366 376 386 (by decide) (by decide),range366_376,range376_386]
  all_goals rfl

private theorem range347_386 : interval 347 386 = [347,349,353,359,367,373,379,383] := by
  rw [split_at 347 366 386 (by decide) (by decide),range347_366,range366_386]
  all_goals rfl

private theorem range309_386 : interval 309 386 = [311,313,317,331,337,347,349,353,359,367,373,379,383] := by
  rw [split_at 309 347 386 (by decide) (by decide),range309_347,range347_386]
  all_goals rfl

private theorem range386_395 : interval 386 395 = [389] := by decide +kernel

private theorem range395_405 : interval 395 405 = [397,401] := by decide +kernel

private theorem range386_405 : interval 386 405 = [389,397,401] := by
  rw [split_at 386 395 405 (by decide) (by decide),range386_395,range395_405]
  all_goals rfl

private theorem range405_414 : interval 405 414 = [409] := by decide +kernel

private theorem range414_424 : interval 414 424 = [419,421] := by decide +kernel

private theorem range405_424 : interval 405 424 = [409,419,421] := by
  rw [split_at 405 414 424 (by decide) (by decide),range405_414,range414_424]
  all_goals rfl

private theorem range386_424 : interval 386 424 = [389,397,401,409,419,421] := by
  rw [split_at 386 405 424 (by decide) (by decide),range386_405,range405_424]
  all_goals rfl

private theorem range424_433 : interval 424 433 = [431] := by decide +kernel

private theorem range433_443 : interval 433 443 = [433,439] := by decide +kernel

private theorem range424_443 : interval 424 443 = [431,433,439] := by
  rw [split_at 424 433 443 (by decide) (by decide),range424_433,range433_443]
  all_goals rfl

private theorem range443_453 : interval 443 453 = [443,449] := by decide +kernel

private theorem range453_463 : interval 453 463 = [457,461] := by decide +kernel

private theorem range443_463 : interval 443 463 = [443,449,457,461] := by
  rw [split_at 443 453 463 (by decide) (by decide),range443_453,range453_463]
  all_goals rfl

private theorem range424_463 : interval 424 463 = [431,433,439,443,449,457,461] := by
  rw [split_at 424 443 463 (by decide) (by decide),range424_443,range443_463]
  all_goals rfl

private theorem range386_463 : interval 386 463 = [389,397,401,409,419,421,431,433,439,443,449,457,461] := by
  rw [split_at 386 424 463 (by decide) (by decide),range386_424,range424_463]
  all_goals rfl

private theorem range309_463 : interval 309 463 = [311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461] := by
  rw [split_at 309 386 463 (by decide) (by decide),range309_386,range386_463]
  all_goals rfl

private theorem range463_472 : interval 463 472 = [463,467] := by decide +kernel

private theorem range472_482 : interval 472 482 = [479] := by decide +kernel

private theorem range463_482 : interval 463 482 = [463,467,479] := by
  rw [split_at 463 472 482 (by decide) (by decide),range463_472,range472_482]
  all_goals rfl

private theorem range482_491 : interval 482 491 = [487] := by decide +kernel

private theorem range491_501 : interval 491 501 = [491,499] := by decide +kernel

private theorem range482_501 : interval 482 501 = [487,491,499] := by
  rw [split_at 482 491 501 (by decide) (by decide),range482_491,range491_501]
  all_goals rfl

private theorem range463_501 : interval 463 501 = [463,467,479,487,491,499] := by
  rw [split_at 463 482 501 (by decide) (by decide),range463_482,range482_501]
  all_goals rfl

private theorem range501_510 : interval 501 510 = [503,509] := by decide +kernel

private theorem range510_520 : interval 510 520 = [] := by decide +kernel

private theorem range501_520 : interval 501 520 = [503,509] := by
  rw [split_at 501 510 520 (by decide) (by decide),range501_510,range510_520]
  all_goals rfl

private theorem range520_530 : interval 520 530 = [521,523] := by decide +kernel

private theorem range530_540 : interval 530 540 = [] := by decide +kernel

private theorem range520_540 : interval 520 540 = [521,523] := by
  rw [split_at 520 530 540 (by decide) (by decide),range520_530,range530_540]
  all_goals rfl

private theorem range501_540 : interval 501 540 = [503,509,521,523] := by
  rw [split_at 501 520 540 (by decide) (by decide),range501_520,range520_540]
  all_goals rfl

private theorem range463_540 : interval 463 540 = [463,467,479,487,491,499,503,509,521,523] := by
  rw [split_at 463 501 540 (by decide) (by decide),range463_501,range501_540]
  all_goals rfl

private theorem range540_549 : interval 540 549 = [541,547] := by decide +kernel

private theorem range549_559 : interval 549 559 = [557] := by decide +kernel

private theorem range540_559 : interval 540 559 = [541,547,557] := by
  rw [split_at 540 549 559 (by decide) (by decide),range540_549,range549_559]
  all_goals rfl

private theorem range559_569 : interval 559 569 = [563] := by decide +kernel

private theorem range569_579 : interval 569 579 = [569,571,577] := by decide +kernel

private theorem range559_579 : interval 559 579 = [563,569,571,577] := by
  rw [split_at 559 569 579 (by decide) (by decide),range559_569,range569_579]
  all_goals rfl

private theorem range540_579 : interval 540 579 = [541,547,557,563,569,571,577] := by
  rw [split_at 540 559 579 (by decide) (by decide),range540_559,range559_579]
  all_goals rfl

private theorem range579_588 : interval 579 588 = [587] := by decide +kernel

private theorem range588_598 : interval 588 598 = [593] := by decide +kernel

private theorem range579_598 : interval 579 598 = [587,593] := by
  rw [split_at 579 588 598 (by decide) (by decide),range579_588,range588_598]
  all_goals rfl

private theorem range598_608 : interval 598 608 = [599,601,607] := by decide +kernel

private theorem range608_618 : interval 608 618 = [613,617] := by decide +kernel

private theorem range598_618 : interval 598 618 = [599,601,607,613,617] := by
  rw [split_at 598 608 618 (by decide) (by decide),range598_608,range608_618]
  all_goals rfl

private theorem range579_618 : interval 579 618 = [587,593,599,601,607,613,617] := by
  rw [split_at 579 598 618 (by decide) (by decide),range579_598,range598_618]
  all_goals rfl

private theorem range540_618 : interval 540 618 = [541,547,557,563,569,571,577,587,593,599,601,607,613,617] := by
  rw [split_at 540 579 618 (by decide) (by decide),range540_579,range579_618]
  all_goals rfl

private theorem range463_618 : interval 463 618 = [463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617] := by
  rw [split_at 463 540 618 (by decide) (by decide),range463_540,range540_618]
  all_goals rfl

private theorem range309_618 : interval 309 618 = [311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617] := by
  rw [split_at 309 463 618 (by decide) (by decide),range309_463,range463_618]
  all_goals rfl

private theorem range0_618 : interval 0 618 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617] := by
  rw [split_at 0 309 618 (by decide) (by decide),range0_309,range309_618]
  all_goals rfl

private theorem range618_627 : interval 618 627 = [619] := by decide +kernel

private theorem range627_636 : interval 627 636 = [631] := by decide +kernel

private theorem range618_636 : interval 618 636 = [619,631] := by
  rw [split_at 618 627 636 (by decide) (by decide),range618_627,range627_636]
  all_goals rfl

private theorem range636_645 : interval 636 645 = [641,643] := by decide +kernel

private theorem range645_655 : interval 645 655 = [647,653] := by decide +kernel

private theorem range636_655 : interval 636 655 = [641,643,647,653] := by
  rw [split_at 636 645 655 (by decide) (by decide),range636_645,range645_655]
  all_goals rfl

private theorem range618_655 : interval 618 655 = [619,631,641,643,647,653] := by
  rw [split_at 618 636 655 (by decide) (by decide),range618_636,range636_655]
  all_goals rfl

private theorem range655_664 : interval 655 664 = [659,661] := by decide +kernel

private theorem range664_674 : interval 664 674 = [673] := by decide +kernel

private theorem range655_674 : interval 655 674 = [659,661,673] := by
  rw [split_at 655 664 674 (by decide) (by decide),range655_664,range664_674]
  all_goals rfl

private theorem range674_683 : interval 674 683 = [677] := by decide +kernel

private theorem range683_693 : interval 683 693 = [683,691] := by decide +kernel

private theorem range674_693 : interval 674 693 = [677,683,691] := by
  rw [split_at 674 683 693 (by decide) (by decide),range674_683,range683_693]
  all_goals rfl

private theorem range655_693 : interval 655 693 = [659,661,673,677,683,691] := by
  rw [split_at 655 674 693 (by decide) (by decide),range655_674,range674_693]
  all_goals rfl

private theorem range618_693 : interval 618 693 = [619,631,641,643,647,653,659,661,673,677,683,691] := by
  rw [split_at 618 655 693 (by decide) (by decide),range618_655,range655_693]
  all_goals rfl

private theorem range693_702 : interval 693 702 = [701] := by decide +kernel

private theorem range702_712 : interval 702 712 = [709] := by decide +kernel

private theorem range693_712 : interval 693 712 = [701,709] := by
  rw [split_at 693 702 712 (by decide) (by decide),range693_702,range702_712]
  all_goals rfl

private theorem range712_721 : interval 712 721 = [719] := by decide +kernel

private theorem range721_731 : interval 721 731 = [727] := by decide +kernel

private theorem range712_731 : interval 712 731 = [719,727] := by
  rw [split_at 712 721 731 (by decide) (by decide),range712_721,range721_731]
  all_goals rfl

private theorem range693_731 : interval 693 731 = [701,709,719,727] := by
  rw [split_at 693 712 731 (by decide) (by decide),range693_712,range712_731]
  all_goals rfl

private theorem range731_740 : interval 731 740 = [733,739] := by decide +kernel

private theorem range740_750 : interval 740 750 = [743] := by decide +kernel

private theorem range731_750 : interval 731 750 = [733,739,743] := by
  rw [split_at 731 740 750 (by decide) (by decide),range731_740,range740_750]
  all_goals rfl

private theorem range750_759 : interval 750 759 = [751,757] := by decide +kernel

private theorem range759_769 : interval 759 769 = [761] := by decide +kernel

private theorem range750_769 : interval 750 769 = [751,757,761] := by
  rw [split_at 750 759 769 (by decide) (by decide),range750_759,range759_769]
  all_goals rfl

private theorem range731_769 : interval 731 769 = [733,739,743,751,757,761] := by
  rw [split_at 731 750 769 (by decide) (by decide),range731_750,range750_769]
  all_goals rfl

private theorem range693_769 : interval 693 769 = [701,709,719,727,733,739,743,751,757,761] := by
  rw [split_at 693 731 769 (by decide) (by decide),range693_731,range731_769]
  all_goals rfl

private theorem range618_769 : interval 618 769 = [619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761] := by
  rw [split_at 618 693 769 (by decide) (by decide),range618_693,range693_769]
  all_goals rfl

private theorem range769_778 : interval 769 778 = [769,773] := by decide +kernel

private theorem range778_788 : interval 778 788 = [787] := by decide +kernel

private theorem range769_788 : interval 769 788 = [769,773,787] := by
  rw [split_at 769 778 788 (by decide) (by decide),range769_778,range778_788]
  all_goals rfl

private theorem range788_797 : interval 788 797 = [] := by decide +kernel

private theorem range797_807 : interval 797 807 = [797] := by decide +kernel

private theorem range788_807 : interval 788 807 = [797] := by
  rw [split_at 788 797 807 (by decide) (by decide),range788_797,range797_807]
  all_goals rfl

private theorem range769_807 : interval 769 807 = [769,773,787,797] := by
  rw [split_at 769 788 807 (by decide) (by decide),range769_788,range788_807]
  all_goals rfl

private theorem range807_816 : interval 807 816 = [809,811] := by decide +kernel

private theorem range816_826 : interval 816 826 = [821,823] := by decide +kernel

private theorem range807_826 : interval 807 826 = [809,811,821,823] := by
  rw [split_at 807 816 826 (by decide) (by decide),range807_816,range816_826]
  all_goals rfl

private theorem range826_835 : interval 826 835 = [827,829] := by decide +kernel

private theorem range835_845 : interval 835 845 = [839] := by decide +kernel

private theorem range826_845 : interval 826 845 = [827,829,839] := by
  rw [split_at 826 835 845 (by decide) (by decide),range826_835,range835_845]
  all_goals rfl

private theorem range807_845 : interval 807 845 = [809,811,821,823,827,829,839] := by
  rw [split_at 807 826 845 (by decide) (by decide),range807_826,range826_845]
  all_goals rfl

private theorem range769_845 : interval 769 845 = [769,773,787,797,809,811,821,823,827,829,839] := by
  rw [split_at 769 807 845 (by decide) (by decide),range769_807,range807_845]
  all_goals rfl

private theorem range845_854 : interval 845 854 = [853] := by decide +kernel

private theorem range854_864 : interval 854 864 = [857,859,863] := by decide +kernel

private theorem range845_864 : interval 845 864 = [853,857,859,863] := by
  rw [split_at 845 854 864 (by decide) (by decide),range845_854,range854_864]
  all_goals rfl

private theorem range864_873 : interval 864 873 = [] := by decide +kernel

private theorem range873_883 : interval 873 883 = [877,881] := by decide +kernel

private theorem range864_883 : interval 864 883 = [877,881] := by
  rw [split_at 864 873 883 (by decide) (by decide),range864_873,range873_883]
  all_goals rfl

private theorem range845_883 : interval 845 883 = [853,857,859,863,877,881] := by
  rw [split_at 845 864 883 (by decide) (by decide),range845_864,range864_883]
  all_goals rfl

private theorem range883_892 : interval 883 892 = [883,887] := by decide +kernel

private theorem range892_902 : interval 892 902 = [] := by decide +kernel

private theorem range883_902 : interval 883 902 = [883,887] := by
  rw [split_at 883 892 902 (by decide) (by decide),range883_892,range892_902]
  all_goals rfl

private theorem range902_911 : interval 902 911 = [907] := by decide +kernel

private theorem range911_921 : interval 911 921 = [911,919] := by decide +kernel

private theorem range902_921 : interval 902 921 = [907,911,919] := by
  rw [split_at 902 911 921 (by decide) (by decide),range902_911,range911_921]
  all_goals rfl

private theorem range883_921 : interval 883 921 = [883,887,907,911,919] := by
  rw [split_at 883 902 921 (by decide) (by decide),range883_902,range902_921]
  all_goals rfl

private theorem range845_921 : interval 845 921 = [853,857,859,863,877,881,883,887,907,911,919] := by
  rw [split_at 845 883 921 (by decide) (by decide),range845_883,range883_921]
  all_goals rfl

private theorem range769_921 : interval 769 921 = [769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919] := by
  rw [split_at 769 845 921 (by decide) (by decide),range769_845,range845_921]
  all_goals rfl

private theorem range618_921 : interval 618 921 = [619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919] := by
  rw [split_at 618 769 921 (by decide) (by decide),range618_769,range769_921]
  all_goals rfl

private theorem range921_930 : interval 921 930 = [929] := by decide +kernel

private theorem range930_939 : interval 930 939 = [937] := by decide +kernel

private theorem range921_939 : interval 921 939 = [929,937] := by
  rw [split_at 921 930 939 (by decide) (by decide),range921_930,range930_939]
  all_goals rfl

private theorem range939_948 : interval 939 948 = [941,947] := by decide +kernel

private theorem range948_958 : interval 948 958 = [953] := by decide +kernel

private theorem range939_958 : interval 939 958 = [941,947,953] := by
  rw [split_at 939 948 958 (by decide) (by decide),range939_948,range948_958]
  all_goals rfl

private theorem range921_958 : interval 921 958 = [929,937,941,947,953] := by
  rw [split_at 921 939 958 (by decide) (by decide),range921_939,range939_958]
  all_goals rfl

private theorem range958_967 : interval 958 967 = [] := by decide +kernel

private theorem range967_977 : interval 967 977 = [967,971] := by decide +kernel

private theorem range958_977 : interval 958 977 = [967,971] := by
  rw [split_at 958 967 977 (by decide) (by decide),range958_967,range967_977]
  all_goals rfl

private theorem range977_986 : interval 977 986 = [977,983] := by decide +kernel

private theorem range986_996 : interval 986 996 = [991] := by decide +kernel

private theorem range977_996 : interval 977 996 = [977,983,991] := by
  rw [split_at 977 986 996 (by decide) (by decide),range977_986,range986_996]
  all_goals rfl

private theorem range958_996 : interval 958 996 = [967,971,977,983,991] := by
  rw [split_at 958 977 996 (by decide) (by decide),range958_977,range977_996]
  all_goals rfl

private theorem range921_996 : interval 921 996 = [929,937,941,947,953,967,971,977,983,991] := by
  rw [split_at 921 958 996 (by decide) (by decide),range921_958,range958_996]
  all_goals rfl

private theorem range996_1005 : interval 996 1005 = [997] := by decide +kernel

private theorem range1005_1015 : interval 1005 1015 = [1009,1013] := by decide +kernel

private theorem range996_1015 : interval 996 1015 = [997,1009,1013] := by
  rw [split_at 996 1005 1015 (by decide) (by decide),range996_1005,range1005_1015]
  all_goals rfl

private theorem range1015_1024 : interval 1015 1024 = [1019,1021] := by decide +kernel

private theorem range1024_1034 : interval 1024 1034 = [1031,1033] := by decide +kernel

private theorem range1015_1034 : interval 1015 1034 = [1019,1021,1031,1033] := by
  rw [split_at 1015 1024 1034 (by decide) (by decide),range1015_1024,range1024_1034]
  all_goals rfl

private theorem range996_1034 : interval 996 1034 = [997,1009,1013,1019,1021,1031,1033] := by
  rw [split_at 996 1015 1034 (by decide) (by decide),range996_1015,range1015_1034]
  all_goals rfl

private theorem range1034_1043 : interval 1034 1043 = [1039] := by decide +kernel

private theorem range1043_1053 : interval 1043 1053 = [1049,1051] := by decide +kernel

private theorem range1034_1053 : interval 1034 1053 = [1039,1049,1051] := by
  rw [split_at 1034 1043 1053 (by decide) (by decide),range1034_1043,range1043_1053]
  all_goals rfl

private theorem range1053_1062 : interval 1053 1062 = [1061] := by decide +kernel

private theorem range1062_1072 : interval 1062 1072 = [1063,1069] := by decide +kernel

private theorem range1053_1072 : interval 1053 1072 = [1061,1063,1069] := by
  rw [split_at 1053 1062 1072 (by decide) (by decide),range1053_1062,range1062_1072]
  all_goals rfl

private theorem range1034_1072 : interval 1034 1072 = [1039,1049,1051,1061,1063,1069] := by
  rw [split_at 1034 1053 1072 (by decide) (by decide),range1034_1053,range1053_1072]
  all_goals rfl

private theorem range996_1072 : interval 996 1072 = [997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069] := by
  rw [split_at 996 1034 1072 (by decide) (by decide),range996_1034,range1034_1072]
  all_goals rfl

private theorem range921_1072 : interval 921 1072 = [929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069] := by
  rw [split_at 921 996 1072 (by decide) (by decide),range921_996,range996_1072]
  all_goals rfl

private theorem range1072_1081 : interval 1072 1081 = [] := by decide +kernel

private theorem range1081_1091 : interval 1081 1091 = [1087] := by decide +kernel

private theorem range1072_1091 : interval 1072 1091 = [1087] := by
  rw [split_at 1072 1081 1091 (by decide) (by decide),range1072_1081,range1081_1091]
  all_goals rfl

private theorem range1091_1100 : interval 1091 1100 = [1091,1093,1097] := by decide +kernel

private theorem range1100_1110 : interval 1100 1110 = [1103,1109] := by decide +kernel

private theorem range1091_1110 : interval 1091 1110 = [1091,1093,1097,1103,1109] := by
  rw [split_at 1091 1100 1110 (by decide) (by decide),range1091_1100,range1100_1110]
  all_goals rfl

private theorem range1072_1110 : interval 1072 1110 = [1087,1091,1093,1097,1103,1109] := by
  rw [split_at 1072 1091 1110 (by decide) (by decide),range1072_1091,range1091_1110]
  all_goals rfl

private theorem range1110_1119 : interval 1110 1119 = [1117] := by decide +kernel

private theorem range1119_1129 : interval 1119 1129 = [1123] := by decide +kernel

private theorem range1110_1129 : interval 1110 1129 = [1117,1123] := by
  rw [split_at 1110 1119 1129 (by decide) (by decide),range1110_1119,range1119_1129]
  all_goals rfl

private theorem range1129_1138 : interval 1129 1138 = [1129] := by decide +kernel

private theorem range1138_1148 : interval 1138 1148 = [] := by decide +kernel

private theorem range1129_1148 : interval 1129 1148 = [1129] := by
  rw [split_at 1129 1138 1148 (by decide) (by decide),range1129_1138,range1138_1148]
  all_goals rfl

private theorem range1110_1148 : interval 1110 1148 = [1117,1123,1129] := by
  rw [split_at 1110 1129 1148 (by decide) (by decide),range1110_1129,range1129_1148]
  all_goals rfl

private theorem range1072_1148 : interval 1072 1148 = [1087,1091,1093,1097,1103,1109,1117,1123,1129] := by
  rw [split_at 1072 1110 1148 (by decide) (by decide),range1072_1110,range1110_1148]
  all_goals rfl

private theorem range1148_1157 : interval 1148 1157 = [1151,1153] := by decide +kernel

private theorem range1157_1167 : interval 1157 1167 = [1163] := by decide +kernel

private theorem range1148_1167 : interval 1148 1167 = [1151,1153,1163] := by
  rw [split_at 1148 1157 1167 (by decide) (by decide),range1148_1157,range1157_1167]
  all_goals rfl

private theorem range1167_1176 : interval 1167 1176 = [1171] := by decide +kernel

private theorem range1176_1186 : interval 1176 1186 = [1181] := by decide +kernel

private theorem range1167_1186 : interval 1167 1186 = [1171,1181] := by
  rw [split_at 1167 1176 1186 (by decide) (by decide),range1167_1176,range1176_1186]
  all_goals rfl

private theorem range1148_1186 : interval 1148 1186 = [1151,1153,1163,1171,1181] := by
  rw [split_at 1148 1167 1186 (by decide) (by decide),range1148_1167,range1167_1186]
  all_goals rfl

private theorem range1186_1195 : interval 1186 1195 = [1187,1193] := by decide +kernel

private theorem range1195_1205 : interval 1195 1205 = [1201] := by decide +kernel

private theorem range1186_1205 : interval 1186 1205 = [1187,1193,1201] := by
  rw [split_at 1186 1195 1205 (by decide) (by decide),range1186_1195,range1195_1205]
  all_goals rfl

private theorem range1205_1214 : interval 1205 1214 = [1213] := by decide +kernel

private theorem range1214_1224 : interval 1214 1224 = [1217,1223] := by decide +kernel

private theorem range1205_1224 : interval 1205 1224 = [1213,1217,1223] := by
  rw [split_at 1205 1214 1224 (by decide) (by decide),range1205_1214,range1214_1224]
  all_goals rfl

private theorem range1186_1224 : interval 1186 1224 = [1187,1193,1201,1213,1217,1223] := by
  rw [split_at 1186 1205 1224 (by decide) (by decide),range1186_1205,range1205_1224]
  all_goals rfl

private theorem range1148_1224 : interval 1148 1224 = [1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223] := by
  rw [split_at 1148 1186 1224 (by decide) (by decide),range1148_1186,range1186_1224]
  all_goals rfl

private theorem range1072_1224 : interval 1072 1224 = [1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223] := by
  rw [split_at 1072 1148 1224 (by decide) (by decide),range1072_1148,range1148_1224]
  all_goals rfl

private theorem range921_1224 : interval 921 1224 = [929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223] := by
  rw [split_at 921 1072 1224 (by decide) (by decide),range921_1072,range1072_1224]
  all_goals rfl

private theorem range618_1224 : interval 618 1224 = [619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223] := by
  rw [split_at 618 921 1224 (by decide) (by decide),range618_921,range921_1224]
  all_goals rfl

def early : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617]
def late : List ℕ := [619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223]

theorem early_labels : early.toFinset = (617:ℕ).primesLE := by
  rw [show early = interval 0 618 from range0_618.symm]
  apply Finset.ext
  intro p
  simp [interval,Nat.mem_primesLE]
  omega

theorem late_labels : late.toFinset = (1223:ℕ).primesLE \ (617:ℕ).primesLE := by
  rw [show late = interval 618 1224 from range618_1224.symm]
  apply Finset.ext
  intro p
  simp only [List.mem_toFinset,interval,List.mem_filter,List.Ico.mem,decide_eq_true_eq,
    Finset.mem_sdiff,Nat.mem_primesLE]
  by_cases h : p.Prime <;> simp [h] <;> omega

end Enumeration1223
#print axioms Enumeration1223.early_labels
#print axioms Enumeration1223.late_labels
