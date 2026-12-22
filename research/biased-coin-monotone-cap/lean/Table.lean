import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Delayed

def plus (t k : Nat) : Nat := if t+14 ≤ 2*k then 99 else if 2*k+14 ≤ t then 101 else 100
def pos (t : Nat) : Nat := if t < 40 then 4 else if t < 60 then 2 else 0
def neg (t : Nat) : Nat := if 80 ≤ t then 1 else 0
abbrev Moments := Nat × Nat

def shift (z d : Nat) (a : Moments) : Moments := (a.1 + d*z, a.2+2*d*a.1+d*d*z)
def merge (t k z : Nat) (l r : Moments) : Moments :=
  let a := shift z (neg t) l
  let b := shift z (pos t) r
  let p := plus t k
  ((200-p)*a.1+p*b.1,(200-p)*a.2+p*b.2)

def row (t z : Nat) : Nat → List Moments → List Moments
  | k, l :: r :: xs => merge t k z l r :: row t z (k+1) (r::xs)
  | _, _ => []
def table (n : Nat) : Nat → List Moments
  | 0 => List.replicate (n+1) (0,0)
  | s+1 => row (n-(s+1)) (200^s) 0 (table n s)
def l1 (t : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => pos t + neg t + l1 (t+1) s
def normSq (t : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => (pos t - neg t)^2 + (neg t - pos t)^2 + normSq (t+1) s

def get : List Moments → Nat → Moments
  | [], _ => (0,0)
  | a::_, 0 => a
  | _::l, i+1 => get l i

theorem get_row (t z : Nat) (l : List Moments) (k i : Nat) (h : i+1 < l.length) :
    get (row t z k l) i = merge t (k+i) z (get l i) (get l (i+1)) := by
  induction i generalizing k l with
  | zero =>
    match l with
    | [] | [_] => simp at h
    | _::_::_ => rfl
  | succ i ih =>
    match l with
    | [] | [_] => simp at h
    | a::b::l =>
      rw [row, get]
      change get (row t z (k+1) (b::l)) i = merge t (k+(i+1)) z (get (b::l) i) (get (b::l) (i+1))
      rw [ih, show k+1+i=k+(i+1) by omega]
      simp only [List.length_cons] at *
      omega

theorem len_row (t z : Nat) (l : List Moments) (k : Nat) :
    (row t z k l).length = l.length - 1 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => rw [row, List.length_cons, ih]; simp

theorem len_table (n s : Nat) : (table n s).length = n+1-s := by
  induction s with
  | zero => simp [table]
  | succ s ih => rw [table, len_row, ih]; omega

theorem get_step (t k s : Nat) (h : k ≤ t) :
    get (table (t+(s+1)) (s+1)) k =
      merge t k (200^s) (get (table (t+1+s) s) k) (get (table (t+1+s) s) (k+1)) := by
  rw [table, get_row, Nat.zero_add, Nat.add_sub_cancel, show t+(s+1)=t+1+s by omega]
  rw [len_table]; omega

-- A single kernel evaluation, with the mass denominator 200^240.
def check (a : Moments) : Bool :=
  a.1 == 180*200^240 && decide ((360^2*100+101*880)*200^240 < 400*a.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem computation : check (get (table 240 240) 0) = true := by decide +kernel

theorem nums : l1 0 240 = 360 ∧ normSq 0 240 = 880 := by decide +kernel

end Delayed
