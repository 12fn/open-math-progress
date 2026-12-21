import Data

namespace Periodic

abbrev Label := Fin 16
abbrev Axis := Fin 4

-- The supplied permutation, and its inverse in label order.
def base : List ℕ := [1,8,2,5,3,12,6,7,9,10,11,0,13,4,15,14]
def rank (i : ℕ) : ℕ := [11,0,2,4,13,3,6,7,1,8,9,10,5,12,15,14][i]?.getD 16

def pos (i : Label) (j : Axis) := rank ((i.val + 16 - 4*j.val) % 16)
def coord (i : Label) (j : Axis) := 4 * pos i j + 2

theorem matching : ∀ (i : Label) (j : Axis),
    pos i j < 16 ∧ ((base[pos i j]?.getD 16 + 4*j.val) % 16 = i.val) := by
  decide +kernel

theorem coord_bound (i : Label) (j : Axis) : coord i j < 2^6 := by
  have := (matching i j).1
  unfold coord
  omega

def pick {α : Type} (x y z t : α) (j : Axis) : α :=
  if j.val = 0 then x else if j.val = 1 then y else if j.val = 2 then z else t

def lo := pick a0 a1 a2 a3
def hi := pick b0 b1 b2 b3

def distinct (a b : List ℕ) : ℕ := cmp a b 0 ||| cmp b a 0

def hit (a b : List ℕ) (v : ℕ) : ℕ :=
  let x := constCol 6 v
  let rightOfA := inv (cmp x a 0)
  let leftOfB := inv (cmp b x 0)
  (cmp a b 0 &&& rightOfA &&& leftOfB) ||| (cmp b a 0 &&& (rightOfA ||| leftOfB))

def wire (i : Label) (j : Axis) := hit (lo j) (hi j) (coord i j)
def traceCol (i : Label) := wire i 0 &&& wire i 1 &&& wire i 2 &&& wire i 3

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem cuts : ∀ j : Axis, (lo j).length = 6 ∧ (hi j).length = 6 ∧
    distinct (lo j) (hi j) = ones := by decide +kernel

theorem traces : ∀ i : Label, traceCol i = col 16 i.val := by decide +kernel

end Periodic
