import Mathlib
def rep (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
def sieve (M : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 =>
    let d := j+2
    sieve M j ||| (rep d (M/d) <<< (2*d))
def check (n : ℕ) := (sieve (2*n) (Nat.sqrt (2*n))) &&& 65535
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
#eval check 1000
example : check 1000000 = 55123 := by decide +kernel
