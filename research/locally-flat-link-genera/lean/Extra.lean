import Verify
namespace Annuli

def vector : Nat → List Vec
| 0 => [[]]
| n+1 => let v := vector n
         v.map (0 :: ·) ++ v.map (1 :: ·)
def gauss (A : Mat) : Int :=
  ((vector A.length).map fun x =>
    if dot x (A.map (dot x)) % 2 == 0 then (1:Int) else -1).sum
def sym (A : Mat) := (pencil A (-1)).map (·.map (-·))

def fixDiag (A : Mat) : Mat :=
  if (List.range A.length).any (fun i => (A.getD i []).getD i 0 != 0) then A
  else
    let i := A.findIdx fun r => r.any (· != 0)
    let j := (A.getD i []).findIdx (· != 0)
    let add := fun B : Mat => B.set i (List.zipWith (· + ·) (B.getD i []) (B.getD j []))
    if i == A.length then A else tr (add (tr (add A)))
def inertia : Nat → Mat → Int → Option (Int × Nat)
| 0, _, _ => some (0,0)
| n+1, initial, p =>
  let A := fixDiag initial
  let i := (List.range A.length).findIdx fun j => (A.getD j []).getD j 0 != 0
  if i == A.length then
    if A.all (fun r => r.all (· == 0)) then some (0,n+1) else none
  else
    let adj := fun (r : Vec) => (r.getD i 0) :: r.eraseIdx i
    let r := adj (A.getD i [])
    let d := r.headD 0
    (inertia n (schur r ((A.eraseIdx i).map adj) p) d).map fun (s,z) =>
       (s + (d*p).sign,z)

def certify (V B : Mat) (r h : Nat) : Bool :=
  let W := mul (mul B V) (tr B)
  let k := B.length/2
  square V && B.all (·.length == V.length) && V.length+1 == 2*(k+h)+r &&
  B.length == 2*k && (List.range (2*k+1)).all fun i =>
    let t := Int.ofNat i - Int.ofNat k
    det (pencil W t) == t^k

def sharp (A : Mat) (r h : Nat) : Bool :=
  match inertia A.length (sym A) 1 with
  | some (s,z) => s.natAbs + z + 1 == 2*h+r
  | none => false

def minorTest (A : Mat) (p i : Nat) (once : Bool) : Bool :=
  let H := sym A
  let D := (det H).natAbs
  let b := (-1:Int)^(A.length/2) * det (minor H i)
  i < A.length && (p > 2) && (List.range (p-2)).all (fun j => p % (j+2) != 0) &&
    D > 0 && D % p == 0 && (!once || D % (p*p) != 0) &&
    (List.range p).all fun j => b % p != (Int.ofNat j)^2 % p

def two (A : Mat) (i j : Nat) : Bool :=
  let H := sym A
  let D := det H
  let b := (-1:Int)^((A.length-2)/2)
  let I := List.range H.length
  D % 9 == 0 && b * (D / 9) % 3 == 2 &&
    i < j && j < H.length && b * det (minor (minor H j) i) % 3 == 2 &&
    I.all fun a => I.all fun c =>
      det ((H.eraseIdx a).map (·.eraseIdx c)) % 3 == 0
end Annuli
