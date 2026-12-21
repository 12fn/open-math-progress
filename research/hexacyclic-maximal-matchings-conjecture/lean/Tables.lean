/-!
Additional arithmetic check. One base 2^100 digit per column of every product
in a family, concatenated in the same order in all eight rows.
See faithfulness.md for encoding, bounds and scope of verification.
-/
namespace Tables

structure Rows where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def Rows.zip (fn : Nat → Nat → Nat) (x y : Rows) : Rows :=
  ⟨fn x.a y.a, fn x.b y.b, fn x.c y.c, fn x.d y.d,
   fn x.e y.e, fn x.f y.f, fn x.g y.g, fn x.h y.h⟩

def Rows.every (fn : Nat → Nat → Bool) (x y : Rows) : Bool :=
  fn x.a y.a && fn x.b y.b && fn x.c y.c && fn x.d y.d &&
  fn x.e y.e && fn x.f y.f && fn x.g y.g && fn x.h y.h

structure Family where
  n : Nat
  rows : Rows

def w : Nat := 100

def unit : Family :=
  ⟨1,1,2^w,2^(2*w),2^(3*w),2^(4*w),2^(5*w),2^(6*w),2^(7*w)⟩

-- Prefixing a letter takes these linear combinations of the rows.
def A (x : Family) : Family :=
  let ⟨a,b,c,d,e,f,g,h⟩ := x.rows
  ⟨x.n, a+a+c+f+h, a+f, a+b+c+g+h, a+c, b+c, a+d+e+f+h, d+f, a+e+g+h⟩

def B (x : Family) : Family :=
  let ⟨a,b,c,d,e,f,g,h⟩ := x.rows
  ⟨x.n, a+d+e+f+g+h, a+e+g+h, a+d+e+f+h, a+f+g+h,
   a+f+h, a+b+c, b+c, a+c⟩

def P (x : Family) : Family :=
  let ⟨a,b,c,d,e,f,g,h⟩ := x.rows
  ⟨x.n, a,d,f,b,g,c,e,h⟩

def C (x : Family) := P (B (P x))
def D (x : Family) := B (P x)

def cat (x y : Family) : Family :=
  ⟨x.n+y.n,x.rows.zip (fun a b => a + (b <<< (8*w*x.n))) y.rows⟩

def angular (x : Family) := cat (B x) (C x)
def anyABC (x : Family) := cat (A x) (angular x)
def anyBD (x : Family) := cat (B x) (D x)

def rep (f : Family → Family) : Nat → Family → Family
  | 0, x => x
  | n+1, x => f (rep f n x)

def abc := rep anyABC
def bd := rep anyBD

-- One high bit per digit prevents borrows. Test all differences >= k.
def ge (x y : Family) (k : Nat) : Bool :=
  let ones := ((1 <<< (8*w*x.n))-1) / (2^w-1)
  let guard := ones <<< (w-1)
  x.n == y.n && x.rows.every
    (fun a b => ((guard + a - (b + k*ones)) &&& guard) == guard) y.rows

def localCheck (l : Family → Family) (p q : Family → Family)
    (v : Family) (m : Nat) : Bool :=
  let x := l (p v)
  let y := l (q v)
  ge x y m && !(ge x y (m+1))

set_option maxHeartbeats 0
theorem row1 : localCheck (abc 3) (A ∘ A) (B ∘ B) (abc 3 unit) 12 = true := by decide +kernel
theorem row2 : localCheck (abc 3) (A ∘ A) (B ∘ C) (abc 4 unit) 34 = true := by decide +kernel
theorem row3 : localCheck (abc 2 ∘ A) A B (A (abc 2 unit)) 13 = true := by decide +kernel
theorem row4 : localCheck (abc 4) (A ∘ B ∘ A) (B ∘ B ∘ B) (abc 4 unit) 447 = true := by decide +kernel
theorem row5 : localCheck (abc 2 ∘ angular ∘ angular) (A ∘ B) (B ∘ B)
    (angular (abc 4 unit)) 18 = true := by decide +kernel
theorem row6 : localCheck (bd 4) (D ∘ D) (B ∘ B) (bd 5 unit) 44 = true := by decide +kernel
theorem row7 : localCheck (bd 3 ∘ B) D B (B (bd 4 unit)) 84 = true := by decide +kernel

def ones (n : Nat) := ((1 <<< (8*w*n))-1)/((1 <<< (8*w))-1)

def traces (x : Family) : Nat :=
  let ⟨a,b,c,d,e,f,g,h⟩ := x.rows
  let sums := a + (b >>> w) + (c >>> (2*w)) + (d >>> (3*w)) +
      (e >>> (4*w)) + (f >>> (5*w)) + (g >>> (6*w)) + (h >>> (7*w))
  sums &&& (ones x.n * ((1 <<< w)-1))

def countLT (x : Family) (t : Nat) : Nat :=
  let guard := ones x.n <<< (w-1)
  let flags := ((guard + traces x - ones x.n * t) &&& guard) >>> (w-1)
  x.n - flags % ((1 <<< (8*w))-1)

def short (n low next pen high nl nn : Nat)
    (lm nm : Family → Family) : Bool :=
  let x := abc n unit
  x.n == 3^n &&
  countLT x low == 0 && countLT x (low+1) == nl &&
  countLT x next == nl && countLT x (next+1) == nl+nn &&
  countLT x pen == x.n-(2*n+1) && countLT x (pen+1) == x.n-1 &&
  countLT x high == x.n-1 && countLT x (high+1) == x.n &&
  traces (lm unit) == low && traces (nm unit) == next &&
  traces (rep A (n-1) (B unit)) == pen && traces (rep A n unit) == high

theorem h5 : short 5 813 817 953 1055 10 10 (rep B 3 ∘ rep C 2) (A ∘ rep B 4)
    = true := by decide +kernel
theorem h6 : short 6 3036 3118 3858 4210 2 6 (rep B 6) (rep B 3 ∘ rep C 3)
    = true := by decide +kernel
theorem h7 : short 7 11677 11850 15510 16931 2 14 (rep B 7) (rep B 6 ∘ C)
    = true := by decide +kernel
theorem h8 : short 8 44503 45264 62290 68105 2 16 (rep B 8) (rep B 3 ∘ rep C 5)
    = true := by decide +kernel
theorem h9 : short 9 169285 172417 250333 273734 2 18 (rep B 9) (rep B 8 ∘ C)
    = true := by decide +kernel
theorem h10 : short 10 645840 657201 1006222 1100103 2 20 (rep B 10) (rep B 9 ∘ C)
    = true := by decide +kernel

theorem upperPair1 : localCheck (rep A 3) (A ∘ B) (B ∘ B) (rep A 3 unit) 24
    = true := by decide +kernel
theorem upperPair2 : localCheck (rep A 3) (A ∘ B) (B ∘ C) (rep A 3 unit) 33
    = true := by decide +kernel
theorem lowerABA : localCheck (rep B 3) (A ∘ B ∘ A) (B ∘ B ∘ C) (rep B 3 unit) 306
    = true := by decide +kernel
theorem lowerA : localCheck (rep B 5) A C (rep B 5 unit) 942
    = true := by decide +kernel

def empty : Family := ⟨0,0,0,0,0,0,0,0,0⟩

def unite (xs : List Family) := xs.foldr cat empty

-- Left multiply by every Eij. The j-th input row is copied into
-- the i-th output row, all other rows being zero.
def units (x : Family) : Family :=
  let ⟨a,b,c,d,e,f,g,h⟩ := x.rows
  unite ([a,b,c,d,e,f,g,h].map fun r =>
    let n := x.n
    unite [⟨n,r,0,0,0,0,0,0,0⟩, ⟨n,0,r,0,0,0,0,0,0⟩,
           ⟨n,0,0,r,0,0,0,0,0⟩, ⟨n,0,0,0,r,0,0,0,0⟩,
           ⟨n,0,0,0,0,r,0,0,0⟩, ⟨n,0,0,0,0,0,r,0,0⟩,
           ⟨n,0,0,0,0,0,0,r,0⟩, ⟨n,0,0,0,0,0,0,0,r⟩])

def longGap (x : Family) := rep B 8 (units (rep B 8 x))
def shortGaps (x : Family) := unite ((List.range 15).map fun i => rep B (i+1) x)

def traceGE (x y : Family) (k : Nat) : Bool :=
  let guard := ones x.n <<< (w-1)
  x.n == y.n &&
    ((guard + traces x - (traces y + k*ones x.n)) &&& guard) == guard

def traceMin (x y : Family) (k : Nat) :=
  traceGE x y k && !(traceGE x y (k+1))

def pairs (f : Nat → Nat → Family) :=
  unite ((List.range 15).map fun i =>
    unite (((List.range 15).filter fun j => 9 ≤ i+j+2).map fun j => f (i+1) (j+1)))

theorem shortShort : traceMin
    (pairs fun p q => D (rep B p (D (rep B q unit))))
    (pairs fun p q => D (D (rep B (p+q) unit))) 768 = true := by decide +kernel

theorem shortLong : traceMin
    (D (shortGaps (D (longGap unit))))
    (D (D (shortGaps (longGap unit)))) 7055544 = true := by decide +kernel

theorem longLong : traceMin
    (D (longGap (D (longGap unit))))
    (D (D (longGap (longGap unit)))) 98341742893133 = true := by decide +kernel

#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms h5
#print axioms h6
#print axioms h7
#print axioms h8
#print axioms h9
#print axioms h10
#print axioms upperPair1
#print axioms upperPair2
#print axioms lowerABA
#print axioms lowerA
#print axioms shortShort
#print axioms shortLong
#print axioms longLong
end Tables
