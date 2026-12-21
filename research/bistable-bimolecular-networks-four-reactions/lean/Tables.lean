import Mathlib.Data.Int.Basic

/-! Kernel-checked residual finite classification. This file does not import
the real-algebra lemmas or use certificate generation or any input files. -/

namespace Bimolecular

inductive Complex where
  | O | X | Y | A | M | B
  deriving DecidableEq, Repr
open Complex

def xy : Complex → ℤ × ℤ
  | O => (0,0)
  | X => (1,0)
  | Y => (0,1)
  | A => (2,0)
  | M => (1,1)
  | B => (0,2)

def all : List Complex := [O,X,Y,A,M,B]
theorem exhaustive (s : Complex) : s ∈ all := by cases s <;> decide +kernel

abbrev Arrow := Complex × Complex
abbrev Vec := ℤ × ℤ
def diff (e : Arrow) : Vec := ((xy e.2).1 - (xy e.1).1, (xy e.2).2 - (xy e.1).2)

structure Net where
  row : Arrow
  fromY : Arrow
  turn : Arrow
  last : Arrow
  deriving DecidableEq, Repr

def targets (s : Complex) : List Arrow :=
  (all.filter fun t => t != s).map fun t => (s,t)

def systems (s t u : Complex) : List Net :=
  (targets s).flatMap fun e => (targets Y).flatMap fun f =>
    (targets t).flatMap fun g => (targets u).map fun h => ⟨e,f,g,h⟩

/-- Systems in the four source patterns, in fixed order. -/
def pool :=
  systems A M B ++ systems X A M ++ systems X A B ++ systems X M B

/-- At singular L, test the three signed coefficients in proof.md.
At nonsingular L, use the weight cancelling the Y column. -/
def eligible (n : Net) : Bool :=
  let (b,d) := diff n.fromY
  let wt := fun e => b*(diff e).2 - d*(diff e).1
  let sum := fun e => (diff e).1 + (diff e).2
  if b ≤ 0 ∨ d > 0 then false
  else if n.row.1 = A then
    decide (wt n.row < 0 ∧ wt n.turn > 0 ∧ wt n.last < 0)
  else
    let (a,c) := diff n.row
    decide (a < 0 ∧ a*d > b*c ∧ wt n.turn > 0 ∧ sum n.last < 0)

def survivors := pool.filter eligible

def ray (e f : Arrow) : Bool :=
  let (a,b) := diff e
  let (c,d) := diff f
  decide (e.1 = f.1 ∧ a*d=b*c ∧ 0<a*c+b*d)

def same (n m : Net) : Bool :=
  ray n.row m.row && ray n.fromY m.fromY && ray n.turn m.turn && ray n.last m.last

def group2 (s t : Complex) : Net := ⟨(s,O),(Y,A),(M,B),(B,t)⟩
def group3 (s t : Complex) : Net := ⟨(X,O),(Y,A),(A,B),(s,t)⟩

/-- Rates are in row, Y, turn, last order. -/
def witnesses : List (Net × List ℤ) :=
  [(group2 X O, [2,10,18,4]), (group2 X X, [2,6,14,4]),
   (group2 A O, [2,12,20,4]), (group2 A X, [2,8,16,4]), (group2 A A, [2,4,12,4]),
   (group3 B O, [2,10,9,4]), (group3 B X, [2,6,7,4]),
   (group3 M O, [2,10,7,4]), (group3 M X, [2,6,5,4]), (group3 M Y, [2,6,3,4])]

def orange := witnesses.map Prod.fst

/-- Cross product of the columns of a 2 by 2 matrix. -/
def det (v w : Vec) := v.1*w.2 - v.2*w.1
def stable (v w : Vec) : Bool := decide (0 < det v w ∧ v.1+w.2 < 0)

def arrows (n : Net) := [n.row,n.fromY,n.turn,n.last]

def col (n : Net) (rates : List ℤ) (weight : Complex → ℤ) : Vec :=
  ((arrows n).zip rates).foldl (fun (x,y) (e,k) =>
    let m := k * weight e.1
    (x+m*(diff e).1, y+m*(diff e).2)) (0,0)

def verify (n : Net) (rates : List ℤ) : Bool :=
  let val := col n rates
  let linearX := val (fun s => if s=X then 1 else 0)
  let linearY := val (fun s => if s=Y then 1 else 0)
  let origin := if n.row.1=X then stable linearX linearY
    else decide (n.row=(A,O) ∧ linearX=(0,0) ∧ linearY.1+3*linearY.2 < 0)
  rates.length == 4 && rates.all (fun k => decide (0 < k)) &&
    (det (diff n.row) (diff n.fromY) != 0) &&
    (val (fun _ => 1) == (0,0)) &&
    stable (val (fun s => (xy s).1)) (val (fun s => (xy s).2)) && origin

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem tables :
    pool.length = 2500 ∧ survivors.length = 25 ∧
    survivors.all (fun n => (orange.filter (same n)).length == 1) = true ∧
    orange.length = 10 ∧ orange.all (fun n => survivors.contains n) = true ∧
    witnesses.all (fun w => verify w.1 w.2) = true := by
  decide +kernel

#print axioms tables
end Bimolecular
