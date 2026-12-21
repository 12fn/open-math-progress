import Std

namespace Four
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev Edge := Nat × Nat × Nat
abbrev Table := List (List Nat)

def enumerate (E : List Edge) : Nat → List Nat → List (List Edge)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n+1, i :: xs => E.flatMap fun e =>
    if e.1 == i && xs.contains e.2.1 then
      (enumerate E n (xs.erase e.2.1)).map (e :: ·)
    else []

def checkMatches (E : List Edge) (m : Nat) : Bool :=
  let ms := enumerate E 9 (List.range 18)
  E.length == 21 && E.all (fun (i,j,r) => i < j && j < 18 && r > 0) &&
  ms.length == m && E.all (fun e => (ms.filter (fun w => w.contains e)).length == e.2.2)

def entry (B : Table) (i j : Nat) := ((B[i]?).getD [])[j]?.getD 0

def rowOK (E : List Edge) (m D : Nat) (B : Table) (i : Nat) : Bool :=
  let adj := E.filterMap fun (u,v,r) =>
    if i == u then some (v,r) else if i == v then some (u,r) else none
  (List.range 17).all fun j =>
    m * entry B i j == (if i == j then D else 0) +
      (adj.map fun (v,r) => r * entry B v j).sum

def checkInverse (E : List Edge) (m D : Nat) (B : Table) : Bool :=
  B.length == 17 && B.all (fun r => r.length == 17) && D > 0 &&
    (List.range 17).all (rowOK E m D B)

def valueOK (B : Table) (D m p q : Nat) : Bool :=
  let t := ((List.range 17).map (fun i => entry B i i)).sum
  let s := (B.map List.sum).sum
  q > 0 && p*D + q*m*s == q*m*18*t

end Four
