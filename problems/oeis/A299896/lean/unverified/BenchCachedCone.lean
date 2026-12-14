import Cached
open OpenMath.A299896
namespace Test

open BarData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def decodePoints (n code : ℕ) : List Vec := (List.range n).map fun i =>
  let a := (code >>> (19*i)) % 524288
  (((a%128 : ℕ) : ℤ)-32, (((a/128)%64 : ℕ) : ℤ)-32, (((a/8192)%64 : ℕ) : ℤ)-32)
private def p0 : List Vec := decodePoints 100 0x4cb62a1ac153d7ac8ae5d35aa1abd53d72c8ad5d358c2aad53d6ac8ac5d356c2aa995d4ac8ab5d354c2aa595d434ca750c60a9cbd64172e92d61458a9cb96416ae92c61456caca964162e92b61454caca5a6142e92a61452caca1a613b6d2654d5eb1eb97456b09ac65556b1eb57456309ab65554d2ea57455b09aa65552d2ea1b653b09a965550d2e9db65338da558e5cba0b5849632a2b69654ba0b18495b2a2a69652db0a1849532a2969650db09dc69332a286964edb099c692bae245cf5ac22b194d5b4aaa6d752c22ad94d534aa96d750e329d94d4b4aa86d74ee3299d6d2b4aa76d74ce3295d6d23cea3
private theorem e0 : Cached.points 2 0 = p0 := by decide +kernel
private theorem v0 : p0.all Quick.check = true := by decide +kernel
private theorem c0 : CoreScan.checkConeAt 2 Quick.check (0 : Fin 128) = true := by
  rw [← Cached.all_points, e0]
  exact v0

#print axioms c0
end Test
