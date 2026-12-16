import Mathlib
def Q (x : ℕ) := x ^ 3 * (x + 1)
def T (y : ℕ) := y * (y + 1) / 2
def R (z : ℤ) := (z * (3 * z + 2)).toNat
abbrev Masks := ℕ × ℕ

def merge (p q : Masks) : Masks :=
  (p.1 ||| q.1, p.2 ||| q.2 ||| (p.1 &&& q.1))

def shift (p : Masks) (k : ℕ) : Masks := (p.1 <<< k, p.2 <<< k)

def collect (f : ℕ → Masks) : ℕ → Masks
  | 0 => (0, 0)
  | k + 1 => merge (collect f k) (f k)


def bits (u : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bits u p i ||| (p <<< u i)
def bs (r y x : ℕ) := collect (fun i => shift
  (bits T (bits (fun j => R ((j : ℤ)-r)) 1 (2*r+1)) y,0) (Q i)) x
def low (k : ℕ) := ((1 : ℕ) <<< k) - 1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
example : ((bs 578 1415 26).2 ||| low 78611) &&& low 1000001 = low 1000001 := by
  decide +kernel
