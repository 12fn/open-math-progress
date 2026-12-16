import Bands
open HeightSwitch.Wide.Lattice
def shiftFast (n : ℕ) := (2^(n/64))^64 * (2^(n%64))
def fastRoot (n : ℕ) : ℕ → ℕ
  | 0 => shiftFast (n.log2/2+1)
  | i+1 =>
    let x := fastRoot n i
    min x ((x+n/x)/2)
set_option profiler true
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option profiler.threshold 25
def fastBench : ℕ → Bool
  | 0 => true
  | i+1 => fastBench i && decide ((fastRoot ((10^200)^5+i) 14)^2 ≤ (10^200)^5+i)
def slowBench : ℕ → Bool
  | 0 => true
  | i+1 => slowBench i && decide ((guessRoot ((10^200)^5+i) 14)^2 ≤ (10^200)^5+i)
theorem first : fastBench 40 := by decide +kernel
theorem second : slowBench 40 := by decide +kernel
theorem third : Block 1440 1460 := by decide +kernel
