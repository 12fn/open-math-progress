def fastP (n : ℕ) : Bool :=
  if n ≤ 200 then decide n.Prime else n.gcd (Nat.factorial 200) == 1

def walk : ℕ → ℕ → ℕ → ℕ → ℕ
| 0, _, _, s => s
| j+1, i, c, s =>
  let c' := c + (fastP (2*i+1)).toNat - (fastP (i+1)).toNat
  walk j (i+1) c' (s ||| ((fastP c').toNat <<< (i+1)))

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
#time example : (walk 1000 1 1 0).testBit 103 = true := by decide +kernel
#time example : (walk 2000 1 1 0).testBit 103 = true := by decide +kernel
