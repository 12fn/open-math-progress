import TestNat
namespace Orbit

def pos (t x a : Nat) := if a < 5*t then (5*t - 5*x + a) % (5*t) else a
def letter (t x b : Nat) := if b < t then (x+b)%t else t
def digit (L : List Nat) (t i a : Nat) := (L[i]! / 32^a) % 32 % (t+1)
def trial (L : List Nat) (t i : Nat) : Bool :=
  testAll (fun s =>
    let c := total (fun a => if digit L t i a == s then 1 else 0) (5*t+4)
    c == 4 || c == 5) (t+1) &&
  testAll (fun j => testAll (fun z =>
    (i == j && (z == 0 || decide (5 ≤ i))) ||
    total (fun a => if digit L t i a == letter t z (digit L t j (pos t z a)) then 1 else 0)
      (5*t+4) == 4) t) 10
end Orbit
