import Masks
import Std
namespace Six
def width : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | n+1, k+1 => width n (k+1) + width n k

-- Plane j in the truth table for the k-subsets of [0,n).
def plane : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, k+1, j =>
    let b := width n (k+1)
    let l := if j == n then 0 else plane n (k+1) j
    let r := if j == n then 2^(width n k)-1 else plane n k j
    (l % 2^b) ||| (r <<< b)

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => pc n x + if x.testBit n then 1 else 0

theorem address (n k x : Nat) (h : pc n x = k) :
    ∃ i < width n k, ∀ j < n, (plane n k j).testBit i = x.testBit j := by
  induction n generalizing k with
  | zero => simp [pc] at h; simp [← h, width]
  | succ n ih =>
    rw [pc] at h
    cases hb : x.testBit n with
    | false =>
      simp [hb] at h
      obtain ⟨i,hi,he⟩ := ih k h
      cases k with
      | zero =>
        refine ⟨i,by cases n <;> simpa [width] using hi,?_⟩
        intro j hj
        by_cases je : j = n
        · subst j; simp [hb, plane]
        have := he j (by omega)
        cases n <;> simp_all [plane]
      | succ k =>
        refine ⟨i,by rw [width]; omega,?_⟩
        intro j hj
        simp only [plane, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        by_cases je : j = n
        · subst j; simp [hb, Nat.not_le.mpr hi]
        simp [je, hi, Nat.not_le.mpr hi, he j (by omega)]
    | true =>
      cases k with
      | zero => simp [hb] at h
      | succ k =>
        simp [hb] at h
        obtain ⟨i,hi,he⟩ := ih k h
        refine ⟨width n (k+1) + i, by rw [width]; omega,?_⟩
        intro j hj
        simp only [plane, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        by_cases je : j = n
        · subst j; simp [hb, Nat.testBit_two_pow_sub_one, hi]
        simp [je, he j (by omega), Nat.not_lt.mpr (Nat.le_add_right (width n (k+1)) i)]


def get (t a : Nat) := (t >>> (18564 * (a &&& 7))) &&& (2^18564-1)

def hit (x : Nat) := if x == 0 then 0 else
  get table0 (x >>> 0) |||
  get table3 (x >>> 3) |||
  get table6 (x >>> 6) |||
  get table9 (x >>> 9) |||
  get table12 (x >>> 12) |||
  get table15 (x >>> 15)
def full : Nat := 2^18-1
def allSix : Nat := 2^18564-1
def outside (a : Nat) := a ^^^ full
def mixed (a b : Nat) : Nat := hit (a &&& b) &&& hit (a &&& outside b)
def across (a b : Nat) : Nat := mixed a b &&& mixed (outside a) b

inductive Tree where
| l (x : Nat)
| f (left right : Tree)
deriving DecidableEq
open Tree

def tips : Tree → Nat
  | l x => 2^x
  | f a b => tips a ||| tips b

def size : Tree → Nat
  | l _ => 1
  | f a b => size a + size b

def sides : Tree → List Nat
  | l _ => []
  | f a b => tips (f a b) :: (sides a ++ sides b)

def union {α} (g : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => (g x) ||| union g xs

def cover (t u : Tree) := union (fun a => union (across a) (sides u)) (sides t)

def valid (t : Tree) := (size t == 18 && tips t == full)
def good (t u : Tree) := valid t && valid u && (cover t u == allSix)

def Found (xs : List Tree) : Prop := ∀ t ∈ xs, ∃ u, good t u = true

theorem append {a b : List Tree} (ha : Found a) (hb : Found b) : Found (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact ha t h
  · exact hb t h

def check : List Tree → List Tree → Bool
  | [], [] => true
  | t :: ts, u :: us => good t u && check ts us
  | _, _ => false

theorem batch {ts : List Tree} (us : List Tree) (h : check ts us = true) : Found ts := by
  induction ts generalizing us with
  | nil => simp [Found]
  | cons t ts ih =>
    cases us with
    | nil => simp [check] at h
    | cons u us =>
      simp only [check, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨u,h.1⟩
      · exact ih us h.2 x hx

end Six
