import Std

/- Condition on successful first-locus transmissions under U.
   Fix the transmitted slots to be the first ones, then expose spare slots. -/
namespace Counts
local instance : Monad List where
  pure a := [a]
  bind l f := l.flatMap f

def more (k : Nat) : List Nat := List.range (k+1)
def nextK (k a : Nat) : Nat := max k (a+1)

def h (a b : Nat) : Nat :=
  1 + (if a == 0 then 1 else 0) + (if b == 0 then 1 else 0) +
  (if a == b then 1 else 0)

def good (w x y z : Nat) : Nat :=
  if (w == y && x == z) || (w == z && x == y) then 1 else 0

def g (i a b c d : Nat) : Nat :=
  good 0 i 0 i + good 0 i 0 d + good 0 i c i + good 0 i c d +
  good 0 b 0 i + good 0 b 0 d + good 0 b c i + good 0 b c d +
  good a i 0 i + good a i 0 d + good a i c i + good a i c d +
  good a b 0 i + good a b 0 d + good a b c i + good a b c d

def hap : List (Nat × Nat) := do
  let a ← more 1
  let k := nextK 1 a
  let b ← more k
  return (nextK k b, h a b)

def geno (i : Nat) : List (Nat × Nat) := do
  let a ← more (i+1)
  let j := nextK (i+1) a
  let b ← more j
  let k := nextK j b
  let c ← more k
  let t := nextK k c
  let d ← more t
  return (nextK t d, g i a b c d)

abbrev Row := Nat × Nat × Nat

def increment (p : Nat × Nat) : List Row → List Row
  | [] => [(p.1,p.2,1)]
  | (k,c,v)::xs =>
    if p.1 == k && p.2 == c then (k,c,v+1)::xs
    else if p.1 < k || (p.1 == k && p.2 < c) then (p.1,p.2,1)::(k,c,v)::xs
    else (k,c,v)::increment p xs

def hist (l : List (Nat × Nat)) := l.foldr increment []
def scale (m : Nat) (l : List Row) : List Row :=
  l.map fun (k,c,v) => (k,c,v*m)
def weight (l : List Row) : List Row := l.map fun (k,c,v) => (k,c,c*v)
def hTable : List Row := [(1,4,1),(2,2,6),(3,1,4)]
def gTable : List Row := [(1,16,1),(2,4,24),(2,6,40),(2,8,48),(2,16,2),
  (3,1,16),(3,2,192),(3,3,128),(3,4,376),(3,8,24),
  (4,1,256),(4,2,656),(4,4,88),(5,1,272),(5,2,96),(6,1,32)]
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem hCount : scale 4 (hist hap) = weight hTable := by decide +kernel
theorem gCount : scale 16 (hist (geno 0 ++ geno 1 ++ geno 1)) = weight gTable := by decide +kernel
 
theorem monogamy : h 1 1 = 2 ∧ g 0 1 1 1 1 = 6 ∧ g 1 2 3 2 3 = 4 := by decide +kernel
#print axioms hCount
 
#print axioms gCount
#print axioms monogamy
end Counts
