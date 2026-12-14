import Cached
open OpenMath.A299896
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def packed : ℕ := 0x66ae8b45b41aaf9ed98ce6ece6b45b3daaf9cd98cd6ece6386b2daaf9ad98cc6ece5b86b29cb792d98cb6ece5386b25cb790e9cc768b28355d3db309cdd94d70d26355d39b309add94c70d25b96d29b3098dd94b70d25396d25d3890dd94a70d24b96d21d388eedd466ab67b65f39bb19ae19cc72d65b65f35bb198e19cb72d653a6f25bb196e19ca72d64ba6f21db98ee19c972d643a6f1ddb98cf1dc56cba7376135c3298e5a4b74da5376131c3296e5a4a74da4bb7121c3294e5a4974da43b711de3a8ce5a4874da3bb7119e3a8af5e446ebe6b86331cb396e9aca76de4b8632dcb394e9ac976de43c731dcb392e9ac876de3bc7319ebb8ae9ac776de33c7315ebb88f9ec3
def cells : List BarData.Vec := (List.range 100).map fun i =>
  let a := (packed >>> (21*i)) % (2^21)
  (((a%128 : ℕ) : ℤ)-64, (((a/128)%128 : ℕ) : ℤ)-64, (((a/16384)%128 : ℕ) : ℤ)-64)

theorem equality : Cached.points 2 0 = cells := by decide +kernel
theorem valid : cells.all Quick.check = true := by decide +kernel
#print axioms valid
