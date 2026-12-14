import Lean
def P (k : Nat) : Int :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*P (k-1) - 4*P (k-2) + if k%2=0 then -P (k/2) else P (k/2)
termination_by k

def Q (k : Nat) : Int :=
  if k < 4 then (if k = 1 then -6 else if k = 2 then -26 else -124)
  else 8*Q (k-1) - 16*Q (k-2) +
    2^(k-1-k/2) * (if k%2=0 then -Q (k/2) else Q (k/2))
termination_by k

def testA : Nat → Int
  | 0 => 0
  | i+1 => 4 * testA i - 6 + 2*(1-((i+1:Nat):Int))*P (i+1)

def testD : Nat → Int
  | 0 => 9
  | i+1 => 8 * testD i - 33*2^(i+1) + (3-2*((i+1:Nat):Int))*Q (i+1)

def clearTo : Nat → Bool
  | 0 => true
  | h+1 => clearTo h && (decide (h+1 < 4) ||
      decide (testA (h+1) % ((h+1:Nat):Int) ≠ 0) ||
      decide (testD (h+1) % (2*((h+1:Nat):Int)-1) ≠ 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_part : clearTo 64 = true := by decide +kernel
