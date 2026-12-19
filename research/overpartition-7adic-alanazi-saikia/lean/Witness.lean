import Bounds

/-! Kernel verification of the polynomial comparison in proof section 7. -/
namespace Tower.Packed
noncomputable section

def iterateFactors (d : ℕ) : ℕ → Expr
  | 0 => scalar 1
  | t+1 => times (iterateFactors d t) (minus (scalar 1) (shift (d*(t+1))))

def power (x : Expr) : ℕ → Expr
  | 0 => scalar 1
  | n+1 => times x (power x n)

def part (d n : ℕ) := power (iterateFactors d (71/d)) n

def product8 (a b c d e f g h : ℕ) : Expr :=
  let p := times (part 1 a) (part 2 b)
  let q := times (part 4 c) (part 8 d)
  let r := times (part 7 e) (part 14 f)
  let s := times (part 28 g) (part 56 h)
  times (times p q) (times r s)

/-- Exponents after reversing and adding the clearing vector. -/
def cleared (a i : ℕ) : Expr :=
  match i with
  | 0 => product8 3 2 (29-2*a) (4*a)   2 2 (2+2*a) (49-4*a)
  | 1 => product8 6 1 (25-2*a) (2+4*a) 1 3 (4+2*a) (47-4*a)
  | 2 => product8 0 10 (22-2*a) (2+4*a) 3 0 (5+2*a) (47-4*a)
  | 3 => product8 3 4 (23-2*a) (4+4*a) 2 0 (8+2*a) (45-4*a)
  | 4 => product8 5 0 (28-2*a) (1+4*a) 0 6 (3+2*a) (46-4*a)
  | _ => product8 3 5 (23-2*a) (2+4*a) 2 1 (8+2*a) (44-4*a)

def single (a i : ℕ) : Expr :=
  let coef := (cRows.getD a []).getD i 0
  let k := 80 - ([9,11,11,12,13,14].getD i 0 + 6*a)
  times (scalar coef) (times (shift k) (cleared a i))

def lhs : Expr := (List.range 12).foldl (fun sum a =>
  (List.range 6).foldl (fun acc i => plus acc (single a i)) sum) (scalar 0)

def rhs : Expr :=
  times (times (scalar 2) (minus (shift 3) (shift 31))) (product8 3 2 25 1 2 2 0 54)

def comparison := minus lhs rhs

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem small : comparison.size < base.natAbs := by decide +kernel

theorem packed : comparison.val % modulus = 0 := by decide +kernel

theorem principal : ∀ n < 72, comparison.poly.coeff n = 0 := by
  let x := times comparison (scalar 1)
  have sm : x.size < base.natAbs := by
    change comparison.size * Int.natAbs 1 < _
    simpa using small
  have ev : x.val = 0 := by
    change comparison.val * 1 % modulus = 0
    rw [mul_one]
    exact packed
  have hv := vanishing x sm ev
  change ∀ n < 72, (comparison.poly * Polynomial.C 1).coeff n = 0 at hv
  rw [map_one, mul_one] at hv
  exact hv

#print axioms principal
end
end Tower.Packed
