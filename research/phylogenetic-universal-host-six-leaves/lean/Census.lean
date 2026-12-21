import Verify
namespace Six
open Tree

-- Binary preorder number with one bit per vertex, ignoring leaf labels.
def key : Tree → Nat
  | l _ => 0
  | f x y => 2^(2*(size x + size y)-2) + key x * 2^(2*size y-1) + key y

def ordered (x y : Tree) : Bool :=
  size x < size y || (size x == size y && key x ≤ key y)

def push (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y::ys => if key x ≤ key y then x::y::ys else y::push x ys

def roots : Nat → Nat → List Tree
  | 0, _ => []
  | _+1, 0 => []
  | _+1, 1 => [l 0]
  | d+1, m+2 =>
    let unsorted := (List.range (m+1)).flatMap fun i =>
      if i+1 ≤ m+1-i then
        (roots d (i+1)).flatMap fun a =>
          ((roots d (m+1-i)).filter fun b => ordered a b).map (f a)
      else []
    unsorted.foldr push []

def numbered : Tree → Nat → Tree
  | l _, i => l i
  | f a b, i => f (numbered a i) (numbered b (i + size a))

def doubleCentre :=
  (roots 9 9).flatMap fun a =>
    ((roots 9 9).filter fun b => ordered a b).map (f a)

def triples (i j k : Nat) :=
  (roots 9 i).flatMap fun a =>
    (roots 9 j).flatMap fun b =>
      if ordered a b then
        ((roots 9 k).filter fun c => ordered b c).map (fun c => f a (f b c))
      else []

def singleCentre :=
  (List.range 9).flatMap fun i =>
    (List.range 9).flatMap fun j =>
      let k := 18-i-j
      if i ≤ j && j ≤ k && k ≤ 8 then triples i j k else []

def census := (doubleCentre ++ singleCentre).map (fun t => numbered t 0)
end Six
