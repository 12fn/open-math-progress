import Lean
def cached (f : (Nat → Int) → Nat → Int) : Nat → Nat → Int
  | 0 => fun _ => 0
  | k+1 => fun i => if i = k+1 then f (cached f k) (k+1) else cached f k i

def nextP (v : Nat → Int) (k : Nat) : Int :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*v (k-1) - 4*v (k-2) + if k%2=0 then -v (k/2) else v (k/2)

def nextQ (v : Nat → Int) (k : Nat) : Int :=
  if k < 4 then (if k = 1 then -6 else if k = 2 then -26 else -124)
  else 8*v (k-1) - 16*v (k-2) +
    2^(k-1-k/2) * (if k%2=0 then -v (k/2) else v (k/2))

def ca : Nat → Int
  | 0 => 0
  | i+1 => 4 * ca i - 6 + 2*(1-((i+1:Nat):Int))*cached nextP (i+1) (i+1)

def cdv : Nat → Int
  | 0 => 9
  | i+1 => 8 * cdv i - 33*2^(i+1) + (3-2*((i+1:Nat):Int))*cached nextQ (i+1) (i+1)

def clearTo : Nat → Bool
  | 0 => true
  | h+1 => clearTo h && (decide (h+1 < 4) ||
      decide (ca (h+1) % ((h+1:Nat):Int) ≠ 0) ||
      decide (cdv (h+1) % (2*((h+1:Nat):Int)-1) ≠ 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_part : clearTo 512 = true := by decide +kernel
