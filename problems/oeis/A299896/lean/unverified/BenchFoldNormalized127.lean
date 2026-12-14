import FoldNormalized
open OpenMath.A299896
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def normalizedCheck (p : OpenMath.A299896.BarData.Vec) := FoldNormalized.withVec p FoldNormalized.check
theorem normalizedCheck_eq (p : OpenMath.A299896.BarData.Vec) : normalizedCheck p = OpenMath.A299896.Quick.check p := by
 rw [normalizedCheck, FoldNormalized.withVec_eq, FoldNormalized.check_eq]
def decodeLocal (b : BarData.Vec) (sx sy : ℕ) (codes : List ℕ) : List BarData.Vec :=
  codes.map fun a =>
    (((a%sx : ℕ) : ℤ)+b.1, (((a/sx)%sy : ℕ) : ℤ)+b.2.1, ((a/(sx*sy) : ℕ) : ℤ)+b.2.2)
private def p127 : List BarData.Vec := decodeLocal (1,1,1) 8 16 [1,137,273,409,545,139,275,411,547,683,277,413,549,685,821,393,529,665,801,937,531,667,803,939,1075,669,805,941,1077,1213,785,921,1057,1193,1329,923,1059,1195,1331,1467,1061,1197,1333,1469,1605,1177,1313,1449,1585,1721,1315,1451,1587,1723,1859,1453,1589,1725,1861,1997,0,136,272,408,138,274,410,546,276,412,548,684,392,528,664,800,530,666,802,938,668,804,940,1076,784,920,1056,1192,922,1058,1194,1330,1060,1196,1332,1468,1176,1312,1448,1584,1314,1450,1586,1722,1452,1588,1724,1860,265,401,537,673,403,539,675,811,541,677,813,949,657,793,929,1065,795,931,1067,1203,933,1069,1205,1341,1049,1185,1321,1457,1187,1323,1459,1595,1325,1461,1597,1733,128,264,400,536,672,266,402,538,674,810,404,540,676,812,948,520,656,792,928,1064,658,794,930,1066,1202,796,932,1068,1204,1340,912,1048,1184,1320,1456,1050,1186,1322,1458,1594,1188,1324,1460,1596,1732]
theorem e : Cached.points 2 127 = p127 := by decide +kernel
theorem v : p127.all normalizedCheck = true := by decide +kernel
#print axioms v
