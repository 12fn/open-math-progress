import Std

namespace B8

-- Slot s is represented by the single bit 2^s. The order is for branching.
def order := [32,2048,16,128,1024,8192,1,2,4096,64,4,8,512,256]
def home (m x : Nat) : Bool := m &&& x != 0
def bit (m x : Nat) : Nat := (home m x).toNat
def rebuild (xs : List Nat) (m : Nat) := (xs.map fun x => if home m x then x else 0).sum

-- Count the low fourteen bits. Written out to make kernel reduction cheap.
def pop (m : Nat) : Nat :=
  m%2 + m/2%2 + m/4%2 + m/8%2 + m/16%2 + m/32%2 + m/64%2 +
  m/128%2 + m/256%2 + m/512%2 + m/1024%2 + m/2048%2 + m/4096%2 + m/8192%2

def repeats (m : Nat) : Nat := 8191 ^^^ ((m ^^^ (m >>> 1)) &&& 8191)
def breaks (m : Nat) := pop (repeats m)
def triples (m : Nat) := pop (repeats m &&& (repeats m >>> 1))
def price (m : Nat) := breaks m + triples m

structure Rows where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  r6 : Nat
  r7 : Nat

def Rows.get (r : Rows) : Nat → Nat
| 0 => r.r0
| 1 => r.r1
| 2 => r.r2
| 3 => r.r3
| 4 => r.r4
| 5 => r.r5
| 6 => r.r6
| _ => r.r7

def total (r : Rows) (f : Nat → Nat) :=
  f r.r0 + f r.r1 + f r.r2 + f r.r3 + f r.r4 + f r.r5 + f r.r6 + f r.r7

-- Forced home, forced away. At slot 5 four compulsory visitors force
-- the other four teams to be home. The checker derives this in Sound.lean.
def allowed (h a x : Nat) (b : Bool) :=
  if b then a &&& x == 0 else h &&& x == 0

def rowOK (m h a : Nat) : Prop :=
  rebuild order m = m ∧ pop m = 7 ∧
  (order.all fun x => allowed h a x (home m x)) = true

def patterns (r : Rows) : Prop :=
  rowOK r.r0 128 2080 ∧ rowOK r.r1 8192 64 ∧
  rowOK r.r2 0 160 ∧ rowOK r.r3 584 1044 ∧
  rowOK r.r4 8200 2688 ∧ rowOK r.r5 0 4114 ∧
  rowOK r.r6 4112 1064 ∧ rowOK r.r7 16 2082 ∧
  (order.all fun x => total r (fun m => bit m x) == 4) = true

abbrev Pair := Nat × Nat
abbrev Dates := Nat × Nat
abbrev Calendar := Pair → Dates
def pairs : List Pair := (List.range 8).flatMap fun i =>
  ((List.range 8).filter fun j => i < j).map fun j => (i,j)

-- Calendar (i,j) with i < j gives first the slot with i at home,
-- then the slot with j at home, irrespective of chronology.
def datesFor (r : Rows) (i j : Nat) : List Nat :=
  (List.range 14).filter fun s =>
    home (r.get i) (2^s) && !home (r.get j) (2^s)

def apart (p q : Pair) (x y : Dates) : Bool :=
  (p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2) ||
  (x.1 != y.1 && x.1 != y.2 && x.2 != y.1 && x.2 != y.2)

def valid (r : Rows) (g : Calendar) : Prop :=
  patterns r ∧
  (pairs.all fun p =>
    decide ((g p).1 ∈ datesFor r p.1 p.2) &&
    decide ((g p).2 ∈ datesFor r p.2 p.1) &&
    pairs.all fun q => (p == q || apart q p (g q) (g p))) = true

def deficit (d : Dates) : Nat := 4 - ((d.1 - d.2) + (d.2 - d.1))
def sep (g : Calendar) (ps : List Pair) := (ps.map fun p => deficit (g p)).sum
def score (r : Rows) (g : Calendar) :=
  (total r breaks - 6) + total r triples + sep g pairs

theorem budget {r : Rows} {g : Calendar} (bad : score r g < 10) :
    total r price + sep g pairs ≤ 15 := by
  unfold score total at bad
  unfold total price
  omega

end B8
