import Res270
import FortyResult
import Twenty0
import Twenty1
import Twenty2
import Twenty3
import Twenty4
import Twenty5

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem two_fifths_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  apply two_fifths_from fixed_through_270 _ m t hm hr hn
  intro i hlo hhi
  interval_cases i
  · exact twenty_279
  · exact twenty_288
  · exact twenty_297
  · exact twenty_306
  · exact twenty_315
  · exact twenty_324
  · exact twenty_333
  · exact twenty_342
  · exact twenty_351
  · exact twenty_360
  · exact twenty_369
  · exact twenty_378
  · exact twenty_387
  · exact twenty_396
  · exact twenty_405
  · exact twenty_414
  · exact twenty_423
  · exact twenty_432
  · exact twenty_441
  · exact twenty_450
  · exact twenty_459
  · exact twenty_468
  · exact twenty_477
  · exact twenty_486
  · exact twenty_495
  · exact twenty_504
  · exact twenty_513
  · exact twenty_522
  · exact twenty_531
  · exact twenty_540
  · exact twenty_549
  · exact twenty_558
  · exact twenty_567
  · exact twenty_576
  · exact twenty_585
  · exact twenty_594
  · exact twenty_603
  · exact twenty_612
  · exact twenty_621
  · exact twenty_630
  · exact twenty_639
  · exact twenty_648
  · exact twenty_657
  · exact twenty_666
  · exact twenty_675
  · exact twenty_684
  · exact twenty_693
  · exact twenty_702
  · exact twenty_711
  · exact twenty_720
  · exact twenty_729
  · exact twenty_738
  · exact twenty_747
  · exact twenty_756
  · exact twenty_765
  · exact twenty_774
  · exact twenty_783
  · exact twenty_792
  · exact twenty_801
  · exact twenty_810
  · exact twenty_819
  · exact twenty_828
  · exact twenty_837
  · exact twenty_846
  · exact twenty_855
  · exact twenty_864
  · exact twenty_873
  · exact twenty_882
  · exact twenty_891
  · exact twenty_900
  · exact twenty_909
  · exact twenty_918
  · exact twenty_927
  · exact twenty_936
  · exact twenty_945
  · exact twenty_954
  · exact twenty_963
  · exact twenty_972
  · exact twenty_981
  · exact twenty_990
  · exact twenty_999
  · exact twenty_1008
  · exact twenty_1017
  · exact twenty_1026
  · exact twenty_1035
  · exact twenty_1044
  · exact twenty_1053
  · exact twenty_1062
  · exact twenty_1071
  · exact twenty_1080
  · exact twenty_1089
  · exact twenty_1098
  · exact twenty_1107
  · exact twenty_1116
  · exact twenty_1125
  · exact twenty_1134
  · exact twenty_1143
  · exact twenty_1152
  · exact twenty_1161
  · exact twenty_1170
  · exact twenty_1179
  · exact twenty_1188
  · exact twenty_1197
  · exact twenty_1206
  · exact twenty_1215
  · exact twenty_1224
  · exact twenty_1233
  · exact twenty_1242
  · exact twenty_1251
  · exact twenty_1260
  · exact twenty_1269
  · exact twenty_1278
  · exact twenty_1287
  · exact twenty_1296
  · exact twenty_1305
  · exact twenty_1314
  · exact twenty_1323
  · exact twenty_1332
  · exact twenty_1341
  · exact twenty_1350
  · exact twenty_1359
  · exact twenty_1368
  · exact twenty_1377
  · exact twenty_1386
  · exact twenty_1395
  · exact twenty_1404
  · exact twenty_1413
  · exact twenty_1422
  · exact twenty_1431
  · exact twenty_1440
  · exact twenty_1449
  · exact twenty_1458
  · exact twenty_1467
  · exact twenty_1476
  · exact twenty_1485
  · exact twenty_1494
  · exact twenty_1503
  · exact twenty_1512
  · exact twenty_1521

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.two_fifths_nonzero
