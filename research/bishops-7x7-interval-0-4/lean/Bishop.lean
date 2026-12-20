import Std

namespace Bishop
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/- Squares are numbered 7r+c. Only the values on grid matter. -/
abbrev Board := Nat → Bool
def grid := List.range 49
def side (p : Nat) := grid.filter fun i => i % 2 == p

def ray (x d y : Nat) : Bool :=
  let r := x / 7
  let c := x % 7
  let s := y / 7
  let f := y % 7
  if d == 0 then r < s && r + f == s + c
  else if d == 1 then r < s && r + c == s + f
  else if d == 2 then s < r && r + f == s + c
  else s < r && r + c == s + f

def dirs := [0,1,2,3]
def hits (b : Board) (x : Nat) :=
  (dirs.map (fun d => (grid.filter (ray x d)).any b)).count true

def pieces (b : Board) (xs : List Nat) := (xs.filter b).length
def freq (b : Board) (xs : List Nat) (i : Nat) :=
  (xs.filter fun x => !b x && hits b x == i).length

def Balanced (b : Board) : Prop :=
  ∃ t : Nat, 0 < t ∧ ∀ i : Fin 5, freq b grid i.val = t

def exampleBoard : Board := fun x =>
  ([true,false,true,false,true,true,true,
    false,true,false,true,false,true,true,
    true,false,false,false,false,true,true,
    true,false,false,false,false,false,false,
    true,false,false,false,false,false,true,
    true,false,false,false,false,false,false,
    true,false,true,false,false,false,true] : List Bool)[x]?.getD false

theorem witness : Balanced exampleBoard ∧ pieces exampleBoard grid = 19 :=
  ⟨⟨6, by decide, by decide +kernel⟩, by decide +kernel⟩

/- A natural number stores one Boolean per placement. -/
def full (n : Nat) : Nat := (1 <<< (2^n)) - 1
def wave : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    if i == n then full n <<< (2^n)
    else let a := wave n i; a ||| (a <<< (2^n))

def variableAt (n hi i : Nat) :=
  if i < n then wave n i else if hi.testBit (i-n) then full n else 0

def castRay (b : Nat → Nat) (x d : Nat) :=
  (grid.filter (ray x d)).foldr (fun y acc => b y ||| acc) 0

-- Events on each square, including only vacant squares in the last four.
inductive Event where | piece | low | high | four | zero

def event (u : Nat) (e : Event) (b : Nat → Nat) (x : Nat) :=
  let v := u ^^^ b x
  let a := castRay b x 0
  let c := castRay b x 1
  let d := castRay b x 2
  let f := castRay b x 3
  match e with
  | .piece => b x
  | .low => v &&& (u ^^^ ((a &&& c) ||| (d &&& f) ||| ((a ||| c) &&& (d ||| f))))
  | .high => v &&& (((a &&& c) &&& (d ||| f)) ||| ((a ||| c) &&& (d &&& f)))
  | .four => v &&& (a &&& c &&& d &&& f)
  | .zero => v &&& (u ^^^ (a ||| c ||| d ||| f))

-- Six binary digits, least significant first, kept in parallel across placements.
def inc (x : Nat) : List Nat → List Nat
  | [] => []
  | d::ds => (x ^^^ d) :: inc (x &&& d) ds

def counter (xs : List Nat) := xs.foldr inc [0,0,0,0,0,0]

def ge (u : Nat) : List Nat → Nat → Nat
  | [], t => if t == 0 then u else 0
  | d::ds, t =>
    let a := ge u ds (t / 2)
    if t % 2 == 0 then a else (d &&& a) ||| ge u ds (t / 2 + 1)

def checks (p u : Nat) (k l w f z : Nat → Nat) :=
  (k 4 ||| l 15) &&&
  (k 5 ||| (u ^^^ w 3)) &&&
  (k 6 ||| (u ^^^ w 5)) &&&
  (k 7 ||| (u ^^^ w 9)) &&&
  (k 8 ||| (u ^^^ w 11)) &&&
  (k 9 ||| (u ^^^ w 13)) &&&
  (k 10 ||| (u ^^^ w 17)) &&&
  (k 11 ||| (u ^^^ w 20)) &&&
  (if p == 0 then k 11 ||| (u ^^^ w 19) ||| ((u ^^^ z 1) &&& f 7)
   else (k 11 ||| (u ^^^ w 19)) &&&
     (k 5 ||| (u ^^^ w 2) ||| f 1 ||| (u ^^^ z 7) ||| z 8))

def runChecks (p n hi : Nat) :=
  let u := full n
  let b := fun x => variableAt n hi (x/2)
  let bits := fun e => (side p).map (event u e b)
  let cnt := fun xs => ge u (counter xs)
  checks p u (cnt (bits .piece)) (cnt (bits .low))
    (cnt (bits .high ++ bits .four)) (cnt (bits .four)) (cnt (bits .zero))
