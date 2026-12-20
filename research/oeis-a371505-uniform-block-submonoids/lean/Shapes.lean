import Count

namespace UBP

-- Parts of size 1 are implicit, occupying the unused weight.
abbrev Shape := List Nat
def pool : Nat → Nat → Nat → List Shape
  | 0, _, _ => [[]]
  | d+1, cap, w => [] :: (List.range (min cap w - 1)).flatMap fun j =>
      (pool d (j+2) (w-(j+2))).map (List.cons (j+2))

def types (k : Nat) := (pool k k k).tail

def places (x : Nat) : Shape → List Shape
  | [] => []
  | b::bs =>
    let rest := (places x bs).map (List.cons b)
    if x ≤ b then ((b-x)::bs)::rest else rest

def pack : Shape → Shape → Bool
  | [], _ => true
  | x::xs, bs => (places x bs).any (pack xs)

-- a is coarser, b is finer
def below (a b : Shape) : Bool :=
  decide (b.getLastD 0 ≤ a.getLastD 0) && decide (b.sum ≤ a.sum) && pack b a

def apart (a b : Shape) : Bool := !(below a b || below b a)

def row (a : Shape) : List Shape → Nat
  | [] => 0
  | b::bs => (apart a b).toNat + 2 * row a bs

def matrix : List Shape → List Nat
  | [] => []
  | a::as => row a as :: matrix as

end UBP
