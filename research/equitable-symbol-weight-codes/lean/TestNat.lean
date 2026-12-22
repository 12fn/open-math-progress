import Std
def testAll (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => testAll p n && p n

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

