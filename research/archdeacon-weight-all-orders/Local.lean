import Std

/-!
An independent integer check of (6). The five vertices are 0,...,4.
Each row is encoded by the two positive entries of its alternating boundary
signs on the four triples of neighbors. See CHECKS.md for the correspondence.
-/
namespace Local
abbrev Row := Nat × Nat
abbrev Sys := List Row
def labels := [0,1,2,3,4]
def rows : List Row := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def pos (a b : Nat) := if a < b then b-1 else b
def sgn (i : Nat) : Int := if i % 2 == 0 then 1 else -1
-- Adjusted sign at a, in the sorted quad omitting b.
def adj (R : Sys) (a b : Nat) : Int :=
  let p := R[a]!
  let j := pos a b
  let z : Int := if j == p.1 || j == p.2 then 1 else -1
  sgn (a+b-1) * z
def quad (r : Nat) := labels.erase r
def total (R : Sys) (r : Nat) : Int := ((quad r).map (adj R · r)).sum
def odd (R : Sys) (r : Nat) := (total R r).natAbs == 2
def minor (R : Sys) (r : Nat) :=
  ((quad r).find? (fun a => 2 * adj R a r == -total R r)).getD 5
def B (R : Sys) (x y : Nat) : Int :=
  if x < y && odd R x && odd R y then
    let i := minor R y
    let j := minor R x
    let ff : Int := (if i == x then -18 else 17) * (if j == y then -18 else 17)
    let gg := adj R x y * adj R y x * sgn (x+y-1) *
              (if i == x then 4 else 3) * (if j == y then 4 else 3)
    let hh : Int := if i == x || j == y then 0 else if i == j then 2 else -1
    ff + 315 * gg + 665 * hh
  else 0

def eps (a b : Nat) : Int := if a < b then 1 else -1
def parity (a b c d : Nat) :=
  eps a b * eps a c * eps a d * eps b c * eps b d * eps c d

-- A chosen edge ab of the selected triple abc, root r.
-- Return the deterministic shift in L/2 and the coefficient of the fair edge sign.
def shift (R : Sys) (rule r a b c : Nat) : Int × Int :=
  let h := 10 - (r+a+b+c)
  if !odd R h then (0,0) else
    let j := minor R h
    let m := parity a b c r * (total R h / 2)
    if rule == 1 || (rule == 2 && (j == r || j == c)) || (rule == 3 && j == c)
      then ((if j == c || j == r then -m else m),0)
      else (0,1)

-- Twice the expected odd-crossing bit minus twice the original crossing bit.
def pairCost (R : Sys) (i r a b c d : Nat) : Int :=
  let l := parity a b c d * (adj R a r + adj R b r - adj R c r - adj R d r)
  let p := shift R i r a b c
  let q := shift R i r a b d
  let s := shift R i r c d a
  let t := shift R i r c d b
  let fair := p.2 != q.2 || s.2 != t.2
  let z := l + 2 * (p.1 - q.1 - s.1 + t.1)
  let cost : Int := if fair then 1 else if z % 8 == 4 then 2 else 0
  cost - (if l.natAbs == 4 then 2 else 0)

def weighted (R : Sys) (r a b c d : Nat) : Int :=
  let f := fun i => pairCost R i r a b c d
  106 * f 0 + 2 * f 1 + 6 * f 2 + f 3

def rootGap (R : Sys) (r : Nat) : Int :=
  match quad r with
  | [a,b,c,d] =>
    (if odd R r then 22107 else 0) - (labels.map (B R r)).sum -
      35 * (weighted R r a b c d + weighted R r a c d b + weighted R r a d b c)
  | _ => -100000000

def gap (R : Sys) := (labels.map (rootGap R)).sum
def check (R : Sys) : Bool := decide (gap R ≥ 0)
-- Fix the row at 0 to increasing order by relabelling vertices 1 through 4.
-- Split evaluation into small kernel computations.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def block (b c : Row) : Bool :=
  rows.all fun d => rows.all fun e => check [(0,2),b,c,d,e]

theorem t00 : block (0, 1) (0, 1) = true := by decide +kernel
theorem t01 : block (0, 1) (0, 2) = true := by decide +kernel
theorem t02 : block (0, 1) (0, 3) = true := by decide +kernel
theorem t03 : block (0, 1) (1, 2) = true := by decide +kernel
theorem t04 : block (0, 1) (1, 3) = true := by decide +kernel
theorem t05 : block (0, 1) (2, 3) = true := by decide +kernel
theorem t10 : block (0, 2) (0, 1) = true := by decide +kernel
theorem t11 : block (0, 2) (0, 2) = true := by decide +kernel
theorem t12 : block (0, 2) (0, 3) = true := by decide +kernel
theorem t13 : block (0, 2) (1, 2) = true := by decide +kernel
theorem t14 : block (0, 2) (1, 3) = true := by decide +kernel
theorem t15 : block (0, 2) (2, 3) = true := by decide +kernel
theorem t20 : block (0, 3) (0, 1) = true := by decide +kernel
theorem t21 : block (0, 3) (0, 2) = true := by decide +kernel
theorem t22 : block (0, 3) (0, 3) = true := by decide +kernel
theorem t23 : block (0, 3) (1, 2) = true := by decide +kernel
theorem t24 : block (0, 3) (1, 3) = true := by decide +kernel
theorem t25 : block (0, 3) (2, 3) = true := by decide +kernel
theorem t30 : block (1, 2) (0, 1) = true := by decide +kernel
theorem t31 : block (1, 2) (0, 2) = true := by decide +kernel
theorem t32 : block (1, 2) (0, 3) = true := by decide +kernel
theorem t33 : block (1, 2) (1, 2) = true := by decide +kernel
theorem t34 : block (1, 2) (1, 3) = true := by decide +kernel
theorem t35 : block (1, 2) (2, 3) = true := by decide +kernel
theorem t40 : block (1, 3) (0, 1) = true := by decide +kernel
theorem t41 : block (1, 3) (0, 2) = true := by decide +kernel
theorem t42 : block (1, 3) (0, 3) = true := by decide +kernel
theorem t43 : block (1, 3) (1, 2) = true := by decide +kernel
theorem t44 : block (1, 3) (1, 3) = true := by decide +kernel
theorem t45 : block (1, 3) (2, 3) = true := by decide +kernel
theorem t50 : block (2, 3) (0, 1) = true := by decide +kernel
theorem t51 : block (2, 3) (0, 2) = true := by decide +kernel
theorem t52 : block (2, 3) (0, 3) = true := by decide +kernel
theorem t53 : block (2, 3) (1, 2) = true := by decide +kernel
theorem t54 : block (2, 3) (1, 3) = true := by decide +kernel
theorem t55 : block (2, 3) (2, 3) = true := by decide +kernel

theorem five : (rows.all fun b => rows.all fun c => block b c) = true := by
  simp [rows, t00, t01, t02, t03, t04, t05, t10, t11, t12, t13, t14, t15, t20, t21, t22, t23, t24, t25, t30, t31, t32, t33, t34, t35, t40, t41, t42, t43, t44, t45, t50, t51, t52, t53, t54, t55]
#print axioms five

theorem finish (n u e : Int) (hu : 0 ≤ u)
    (bound : 8050*n*e ≤ (35*1317 + 22107*(n-4) + 9363)*u) :
    8050*n*e ≤ (22107*n-32970)*u ∧ 8050*n*e ≤ 22107*n*u := by
  have h : 35*1317 + 22107*(n-4) + 9363 = 22107*n-32970 := by omega
  rw [h, Int.sub_mul] at bound
  rw [Int.sub_mul]
  exact ⟨bound, by omega⟩
#print axioms finish
end Local
