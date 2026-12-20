import Table

/- Kernel calculation of the unrefined enumeration by removing terminal
   cycles of hybrids. See faithfulness.md and proof.md. -/
namespace LevelSeven
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

structure Shape where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def size (x : Shape) := x.a + 2*x.b + 4*x.c + 8*x.d
def len (x : Shape) := x.a + x.b + x.c + x.d

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => sumTo n f + f (n+1)

def sub (x : Shape) (f : Shape → Nat) :=
  sumTo x.a fun a => sumTo x.b fun b => sumTo x.c fun c =>
    sumTo x.d fun d => f ⟨a,b,c,d⟩

def shapes (n : Nat) (f : Shape → Nat) :=
  sumTo (n/8) fun d => sumTo ((n-8*d)/4) fun c =>
  sumTo ((n-8*d-4*c)/2) fun b => sumTo (n-8*d-4*c-2*b) fun a =>
    f ⟨a,b,c,d⟩

def diff (x y : Shape) : Shape := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def aut (x : Shape) :=
  fac x.a * fac x.b * fac x.c * fac x.d * 2^x.b * 4^x.c * 8^x.d

def choose (x y : Shape) := aut x / (aut y * aut (diff x y))

def half (x : Shape) : Shape := ⟨x.b,x.c,x.d,0⟩

abbrev Table := Nat → Shape → Nat

def row (h : Nat) (x : Shape) : Nat :=
  let w := (witness h).getD x.d []
  let v := w.getD x.c []
  let u := v.getD x.b []
  u.getD x.a 0

def discrepancy (n m : Nat) := if n == m then 0 else 1

def treeRhs (t : Shape → Nat) (x : Shape) : Nat :=
  if size x == 0 then 0 else
  let ordered := sub x fun y =>
    if len y == 0 || len y == len x then 0 else
    choose x y * t y * t (diff x y)
  let swapped := if x.a == 0 then 2^len x * t (half x) else 0
  (if size x == 1 then 2 else 0) + ordered + swapped

def first (x : Shape) : Nat :=
  if x.a > 0 then 1 else if x.b > 0 then 2 else if x.c > 0 then 4 else 8

def rest (x : Shape) := diff x
  (if x.a > 0 then ⟨1,0,0,0⟩ else if x.b > 0 then ⟨0,1,0,0⟩
   else if x.c > 0 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩)

-- A cycle of the chosen terminal hybrids. Either empty output, or a
-- nonempty tree of ordinary leaves on each node in the cycle.
def oneCycle (t : Shape → Nat) (i : Nat) (x : Shape) : Nat :=
  if len x == 0 then 1
  else if i == 1 then t x
  else if i == 2 && x.a == 0 then 2^len x * t (half x)
  else if i == 4 && x.a + x.b == 0 then 4^len x * t (half (half x))
  else 0

def outputs (t : Shape → Nat) : Nat → Shape → Shape → Nat
  | 0, _, x => if len x == 0 then 1 else 0
  | n+1, s, x =>
    if len x == 0 then 1
    else if n == 0 then oneCycle t (first s) x
    else sub x fun y => choose x y * oneCycle t (first s) y *
      outputs t n (rest s) (diff x y)

-- Cycles of length i giving two i-cycles are in y. The others, in z,
-- each give one cycle of twice the length.
def attach (x y z : Shape) : Shape :=
  ⟨x.a + 2*y.a, x.b + 2*y.b + z.a, x.c + 2*y.c + z.b, x.d + 2*y.d + z.c⟩

def marked (t : Shape → Nat) (s x : Shape) :=
  sub s fun y => choose s y * t (attach x y (diff s y))

def contribution (t : Table) (n : Nat) (x s : Shape) :=
  let r := n-size s
  let weight := fac n / (fac r * aut s) * 2^(n-len s)
  weight * sub x fun y =>
    choose x y * outputs (t 0) (len s) s y * marked (t r) s (diff x y)

-- Restrict every equation to the earlier part of its finite domain.
def rank (n : Nat) (x : Shape) := 15*n + size x

def restrictTo (t : Table) (r : Nat) : Table := fun m y =>
  if 2*m + size y ≤ 14 ∧ rank m y < r then t m y else 0

def scale (n : Nat) := if n == 0 then 2 else 2^n

def evenTerms (t : Table) (n : Nat) (x : Shape) :=
  if n == 0 then 0 else
  shapes n fun s =>
    if len s != 0 && len s % 2 == 0 then contribution t n x s else 0

def oddTerms (t : Table) (n : Nat) (x : Shape) :=
  if n == 0 then treeRhs (t 0) x else
  shapes n fun s =>
    if len s % 2 == 1 then contribution t n x s else 0

def equation (t : Table) (n : Nat) (x : Shape) : Prop :=
  let u := restrictTo t (rank n x)
  scale n * t n x + evenTerms u n x = oddTerms u n x

def Valid (t : Table) : Prop := ∀ n x, 2*n + size x ≤ 14 → equation t n x

def errors (t : Table) (n : Nat) :=
  shapes (14-2*n) fun x =>
    let u := restrictTo t (rank n x)
    discrepancy (scale n * t n x + evenTerms u n x) (oddTerms u n x)

-- Coefficient of z^k in a product over leaf cycles of g(z^i).
-- prev holds the coefficients of degrees 1, 2, ... in that order.
def productCoeff (prev : List Nat) : Nat → Shape → Nat → Nat
  | 0, _, k => if k == 0 then 1 else 0
  | u+1, x, k =>
    let d := first x
    sumTo (k/d) fun j =>
      if j == 0 || d*j + size (rest x) > k then 0
      else prev.getD (j-1) 0 * productCoeff prev u (rest x) (k-d*j)

def side (t : Table) (prev : List Nat) (k parity : Nat) :=
  sumTo k fun h =>
    shapes (k-h) fun x =>
      if len x % 2 == parity then
        (fac k / (fac h * aut x)) * t h x * productCoeff prev (len x) x (k-h)
      else 0

-- Set the unknown coefficient to zero on the right and transfer it to the left.
def nextCount (t : Table) (prev : List Nat) (k : Nat) :=
  (side t prev k 0 - side t prev k 1) / fac k

def counts (t : Table) : Nat → List Nat
  | 0 => []
  | n+1 => let prev := counts t n
           prev ++ [nextCount t prev (n+1)]

theorem sum_zero {n : Nat} {f : Nat → Nat} (h : sumTo n f = 0) :
    ∀ i ≤ n, f i = 0 := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  | succ n ih =>
    rw [sumTo] at h
    intro i hi
    by_cases e : i = n+1
    · subst i
      omega
    · exact ih (by omega) i (by omega)

theorem shapes_zero {n : Nat} {f : Shape → Nat} (h : shapes n f = 0)
    (x : Shape) (hx : size x ≤ n) : f x = 0 := by
  rcases x with ⟨a,b,c,d⟩
  simp only [size] at hx
  unfold shapes at h
  have h1 := sum_zero h d (by omega)
  have h2 := sum_zero h1 c (by omega)
  have h3 := sum_zero h2 b (by omega)
  exact sum_zero h3 a (by omega)

theorem check_sufficient {t : Table} (h : sumTo 7 (errors t) = 0) : Valid t := by
  intro n x hx
  have z := sum_zero h n (by omega)
  unfold errors at z
  have q := shapes_zero z x (by omega)
  simpa [discrepancy, equation] using q

theorem unique {s t : Table} (hs : Valid s) (ht : Valid t) (r : Nat) :
    restrictTo s r = restrictTo t r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    funext n x
    unfold restrictTo
    split
    next h =>
      have a := hs n x h.1
      have b := ht n x h.1
      unfold equation at a b
      dsimp only at a b
      rw [ih _ h.2] at a
      have pos : 0 < scale n := by
        unfold scale
        split
        · decide
        · exact Nat.pow_pos (by decide)
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel (a.trans b.symm))
    next => rfl

theorem checked : Valid row :=
  check_sufficient (by decide +kernel)

def answer (t : Table) := counts (restrictTo t 120) 7

theorem result : answer row = [1,4,65,1993,91454,5539121,415513391] := by
  decide +kernel

-- Cross-multiplied form of coefficient extraction, including every
-- degree through 7. This also checks that integer divisions are exact.
def exactStep (t : Table) (k : Nat) :=
  let prev := counts t (k-1)
  side t prev k 0 = side t prev k 1 + fac k * nextCount t prev k

theorem exact_steps : ∀ t, Valid t → ∀ k, 1 ≤ k → k ≤ 7 →
    exactStep (restrictTo t 120) k := by
  intro t ht k hk hl
  rw [unique ht checked]
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst k <;> unfold exactStep <;> decide +kernel

theorem certificate : (∃ t, Valid t) ∧
    ∀ t, Valid t → answer t = [1,4,65,1993,91454,5539121,415513391] := by
  refine ⟨⟨row, checked⟩, ?_⟩
  intro t ht
  unfold answer
  rw [unique ht checked]
  exact result

-- Mutation test. Change the h = 7, no ordinary leaves entry by one.
def damaged : Table := fun n x =>
  if n == 7 && size x == 0 then row n x + 1 else row n x

theorem detects_mutation : errors damaged 7 ≠ 0 := by decide +kernel

theorem mutation_invalid : ¬ Valid damaged := by
  intro h
  have q := h 7 ⟨0,0,0,0⟩ (by decide)
  have wrong : ¬ equation damaged 7 ⟨0,0,0,0⟩ := by
    unfold equation
    decide +kernel
  exact wrong q

#print axioms certificate
#print axioms exact_steps
#print axioms detects_mutation
#print axioms mutation_invalid

end LevelSeven
