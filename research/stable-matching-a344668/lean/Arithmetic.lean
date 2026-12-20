import Std
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

namespace Five
abbrev Graph := Nat × List Nat

-- The five low bits of a row code give its neighbours.
def bit (r j : Nat) : Nat := (r >>> j) % 2
def active (r : Nat) := bit r 5
def cols := [0,1,2,3,4]
def degree (r : Nat) := (cols.map (bit r)).sum

-- a = outgoing flag, m = degree, b = marked count, t = special count.
def weight (a m b t : Nat) : Nat :=
  let incoming := 4 - a - m
  120 / ((5 - m + b) * (t+1) * (if a * incoming = 1 then t+2 else 1))

structure Column where
  j : Nat
  a : Nat
  m : Nat
  s : Nat
  stride : Nat

def layout (g : Graph) : List Column × Nat :=
  cols.foldl (fun (acc : List Column × Nat) j =>
    let a := bit g.1 j
    let m := (g.2.map (fun r => bit r j)).sum
    let s := a * (g.2.map (fun r => bit r j * active r)).sum
    (⟨j,a,m,s,acc.2⟩ :: acc.1, acc.2 * (m+1) * (s+1))) ([],128)

def rowAt (r : Nat) : List Column → Nat → Nat → Nat
  | [], b, t => weight (active r) (degree r) b t
  | h::hs, b, t =>
    let noneMarked := rowAt r hs b t
    if bit r h.j = 0 then noneMarked else
    let simple := rowAt r hs (b+1) t <<< h.stride
    let special := if active r * h.a = 1 then
          rowAt r hs (b+1) (t+1) <<< (h.stride * (h.m+2)) else 0
    noneMarked + simple + special

def columnPart (c : Column) (parity : Nat) : Nat :=
  ((List.range (c.m+1)).map fun b =>
    ((List.range (min b c.s + 1)).map fun t =>
      if (b-t) % 2 = parity then
        weight c.a c.m b t <<< ((c.m-b + (c.m+1)*(c.s-t))*c.stride)
      else 0).sum).sum

def coefficient (g : Graph) : Nat :=
  let (cs,size) := layout g
  let rows := (g.2.map fun r => rowAt r cs 0 0).prod
  let columns := (cs.map fun c => columnPart c 0 - columnPart c 1).prod
  let index := size - 128
  ((rows * columns + ((1 <<< index) / 2)) >>> index) % (1 <<< 128)

-- Enumerate ordered images without replacement.
def arrangements : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun x => (arrangements k (xs.erase x)).map (x :: ·)

def moved (p : List Nat) := (cols.filter fun i => p[i]! != i).length
def negative (p : List Nat) : Bool :=
  let inversions := (cols.map fun i =>
    (cols.filter fun j => i < j && p[i]! > p[j]!).length).sum
  (inversions + moved p) % 2 == 1

-- The women-side permutation is written in inverse form.
def graph (p q : List Nat) : Graph :=
  let mask := ((cols.filter fun j => q[j]! != j).map fun j => 1 <<< j).sum
  let rows := cols.map fun i =>
    let used := (1 <<< i) ||| (1 <<< p[i]!) ||| (1 <<< q[i]!)
    (if p[i]! == i then 0 else 32) + (31 - used)
  (mask,rows)

def term (p q : List Nat) : Int :=
  if moved p < moved q || cols.any (fun i => p[i]! != i && p[i]! == q[i]!) then 0 else
  let x := coefficient (graph p q) * (if moved q < moved p then 2 else 1)
  if negative p == negative q then (x : Int) else -(x : Int)

def block (p : List Nat) (first : Nat) : Int :=
  ((arrangements 4 (cols.erase first)).map (fun t => term p (first::t))).sum
def subtotal (p : List Nat) := (cols.map (block p)).sum

def identityP := [0,1,2,3,4]
def two := [1,0,2,3,4]
def three := [1,2,0,3,4]
def four := [1,2,3,0,4]
def twoTwo := [1,0,3,2,4]
def threeTwo := [1,2,0,4,3]
def five := [1,2,3,4,0]

def fixed : Int :=
  subtotal identityP + 10*subtotal two + 20*subtotal three + 30*subtotal four +
  15*subtotal twoTwo + 20*subtotal threeTwo + 24*subtotal five

theorem k1 : subtotal identityP = 8774290430315237376 := by decide +kernel
theorem k2 : subtotal two = -489503543932847616 := by decide +kernel
theorem k3 : subtotal three = -62195149294202784 := by decide +kernel
theorem k4 : subtotal four = -7741079189153728 := by decide +kernel
theorem k22 : subtotal twoTwo = 7472922117913600 := by decide +kernel
theorem k32 : subtotal threeTwo = 865122780214464 := by decide +kernel
theorem k5 : subtotal five = -877672386512160 := by decide +kernel

theorem five_fixed : fixed = 2511451779524795136 := by
  unfold fixed
  rw [k1,k2,k3,k4,k22,k32,k5]
  decide +kernel

theorem five_total : 120 * fixed = 301374213542975416320 := by
  rw [five_fixed]
  decide +kernel

#print axioms five_total
end Five
