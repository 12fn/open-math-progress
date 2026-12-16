import Normalized
open OpenMath.A299896 OpenMath.A299896.BarData
namespace Normalized
theorem all_eq (ps : List OpenMath.A299896.BarData.Vec) : ps.all check = ps.all OpenMath.A299896.Quick.check := by
 congr 1
 funext p
 exact check_eq p
end Normalized
def decodeLocal (b:BarData.Vec) (sx sy:ℕ) (codes:List ℕ):List BarData.Vec:=
  codes.map fun a =>
    (((a%sx:ℕ):ℤ)+b.1,(((a/sx)%sy:ℕ):ℤ)+b.2.1,((a/(sx*sy):ℕ):ℤ)+b.2.2)
private def p0:List BarData.Vec:=decodeLocal (3,-21,-13) 16 32 [5920,5377,4834,4291,3748,5378,4835,4292,3749,3206,4836,4293,3750,3207,2664,4294,3751,3208,2665,2122,5393,4850,4307,3764,3221,4851,4308,3765,3222,2679,4309,3766,3223,2680,2137,3767,3224,2681,2138,1595,4866,4323,3780,3237,2694,4324,3781,3238,2695,2152,3782,3239,2696,2153,1610,3240,2697,2154,1611,1068,4339,3796,3253,2710,2167,3797,3254,2711,2168,1625,3255,2712,2169,1626,1083,2713,2170,1627,1084,541,3812,3269,2726,2183,1640,3270,2727,2184,1641,1098,2728,2185,1642,1099,556,2186,1643,1100,557,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem e0:Cached.points 2 0=p0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v0:p0.all _root_.Normalized.check=true:=by decide +kernel
set_option maxRecDepth 100000 in
private theorem c0:CoreScan.checkConeAt 2 Quick.check (0:Fin 128)=true:=by
  rw [← Cached.all_points,e0,← _root_.Normalized.all_eq]
  exact v0

#print axioms c0
