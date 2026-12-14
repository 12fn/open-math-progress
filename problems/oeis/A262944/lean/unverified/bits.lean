import Mathlib

namespace Binary

def bases : ℕ → ℕ
  | 0 => 0
  | k+1 => bases k ||| (1 <<< (k^2)) ||| (1 <<< (k*(3*k-1)/2))

def join (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))

def shifts (a : ℕ × ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => join (shifts a f i) (a.1 <<< (f i), a.2 <<< (f i))

def tri (i : ℕ) := (i+1)*(i+2)/2

def cover (k y x : ℕ) := shifts (shifts (bases k,0) tri y) (· ^ 4) x

def exc : ℕ :=
  1 ||| (1 <<< 1) ||| (1 <<< 9) ||| (1 <<< 63) ||| (1 <<< 69) |||
    (1 <<< 489) ||| (1 <<< 714) ||| (1 <<< 1089)

def cert (k y x N : ℕ) : Bool :=
  let a := cover k y x
  let mask := (1 <<< N) - 1
  (((a.1 ||| 1) &&& mask) == mask) && (((a.2 ||| exc) &&& mask) == mask)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
example : cert 1024 1448 32 1048576 = true := by decide +kernel
