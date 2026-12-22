import Mathlib.Data.List.Basic

namespace Annuli
abbrev Vec := List Int
abbrev Mat := List Vec
def dot (x y : Vec) := (List.zipWith (· * ·) x y).sum
def tr (A : Mat) := (List.range (A.headD []).length).map fun i => A.map (·.getD i 0)
def mul (A B : Mat) := A.map fun x => (tr B).map (dot x)
def pencil (A : Mat) (t : Int) :=
  List.zipWith (fun r s => List.zipWith (fun x y => t*x-y) r s) A (tr A)
def square (A : Mat) := A.all (·.length == A.length)
def minor (A : Mat) (i : Nat) := (A.eraseIdx i).map (·.eraseIdx i)
def schur (r : Vec) (rows : Mat) (p : Int) : Mat :=
  rows.map fun w => List.zipWith (fun x y => (r.headD 0*x-w.headD 0*y)/p) w.tail r.tail
def bareiss : Nat → Mat → Int → Int
| 0, _, p => p
| n+1, A, p =>
  let i := A.findIdx fun r => r.headD 0 != 0
  if i == A.length then 0 else
  let r := A.getD i []
  (-1:Int)^i * bareiss n (schur r (A.eraseIdx i) p) (r.headD 0)
def det (A : Mat) := bareiss A.length A 1
def upper (V B : Mat) : Bool :=
  let W := mul (mul B V) (tr B)
  let k := B.length/2
  square V && B.all (·.length == V.length) && V.length == 2*k+1 &&
  B.length == 2*k && (List.range (2*k+1)).all fun i =>
    let t := Int.ofNat i - Int.ofNat k
    det (pencil W t) == t^k

def obstruction (V : Mat) (p i : Nat) : Bool :=
  let H := (pencil V (-1)).map (·.map (-·))
  let D := (det H).natAbs
  let b := (-1:Int)^(V.length/2) * det (minor H i)
  square V && V.length % 2 == 1 && i < V.length &&
    (p == 3 || p == 5) && D % p == 0 && D % (p*p) != 0 &&
    (List.range p).all fun j => b % p != (Int.ofNat j)^2 % p
end Annuli
