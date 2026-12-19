import Rows

namespace LCTR
open Finset

/-- The first r widths, allowing zero padding. -/
structure Shape where
  r : ℕ
  w : ℕ → ℕ
  mono : Antitone w
  stop : w r = 0

def Shape.area (s : Shape) := ∑ i ∈ range s.r, s.w i

theorem Shape.tail_zero (s : Shape) {i : ℕ} (hi : s.r ≤ i) : s.w i = 0 :=
  Nat.eq_zero_of_le_zero ((s.mono hi).trans_eq s.stop)

def Shape.top (s : Shape) : Shape where
  r := s.r - 1
  w i := s.w (i+1)
  mono := fun _ _ h => s.mono (Nat.succ_le_succ h)
  stop := s.tail_zero (by omega)

def Shape.left (s : Shape) : Shape where
  r := s.r
  w i := s.w i - 1
  mono := fun _ _ h => Nat.sub_le_sub_right (s.mono h) 1
  stop := by simp [s.stop]

/-- e is the contribution of an empty position. The two moves count
separately even when the two resulting lists agree. -/
def nodes (e : ℕ) (s : Shape) : ℕ :=
  if s.w 0 = 0 then e else 1 + nodes e s.top + nodes e s.left
termination_by s.r + s.w 0
decreasing_by
  · have h := s.mono (Nat.zero_le 1)
    have hr : s.r ≠ 0 := by
      intro hr
      have hs := s.stop
      rw [hr] at hs
      contradiction
    simp only [Shape.top, zero_add]
    omega
  · simp only [Shape.left]
    omega

def downright := nodes 0
def lctr := nodes 1

def square (n : ℕ) : Shape where
  r := n
  w i := if i < n then n else 0
  mono := by
    intro a b h
    simp only
    split <;> split <;> omega
  stop := by simp

@[simp] theorem square_area (n : ℕ) : (square n).area = n^2 := by
  unfold Shape.area square
  simp only
  rw [sum_congr rfl (g := fun _ => n) (fun i hi => if_pos (mem_range.mp hi))]
  simp [sq]

noncomputable def score (s : Shape) : ℝ := ∑ i ∈ range s.r, row i (s.w i)

theorem score_square (n : ℕ) : score (square n) + 1 = rect n n 0 := by
  unfold score square
  simp only
  rw [sum_congr rfl (g := fun i => row i n) (fun i hi => by rw [if_pos (mem_range.mp hi)])]
  exact row_sum n n

theorem row_split (i w : ℕ) :
    row (i+1) w = row i w + row (i+1) (↑(w-1:ℕ)) := by
  cases w with
  | zero => simp
  | succ w =>
    rw [Nat.add_sub_cancel, row_nat, row_nat, row_nat, Nat.succ_add i (w+1),
      Nat.choose_succ_succ', Nat.succ_add i w, Nat.cast_add]
    rfl

theorem score_split (s : Shape) (h : s.w 0 ≠ 0) :
    score s = 1 + score s.top + score s.left := by
  have hr : 0 < s.r := by
    by_contra! he
    exact h (s.tail_zero he)
  have hw : row 0 (s.w 0) = 1 + row 0 (↑(s.w 0-1:ℕ)) := by
    rw [row_nat, row_nat, zero_add, zero_add, Nat.choose_one_right, Nat.choose_one_right,
      zero_add, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]
    ring
  unfold score
  simp only [Shape.top, Shape.left]
  generalize he : s.r = r
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel, sum_range_succ', sum_range_succ' (fun i => row i (↑(s.w i-1:ℕ)))]
    rw [sum_congr rfl (fun i _ => row_split i (s.w (i+1))), sum_add_distrib, hw]
    ring

theorem nodes_formula (e : ℕ) (s : Shape) :
    (nodes e s : ℝ) = (e+1:ℝ) * score s + e := by
  induction s using nodes.induct with
  | case1 s he =>
    have hs : score s = 0 := by
      apply sum_eq_zero
      intro i _
      have hz := Nat.eq_zero_of_le_zero ((s.mono (Nat.zero_le i)).trans_eq he)
      simp [hz]
    rw [nodes, if_pos he, hs, mul_zero, zero_add]
  | case2 s he ht hl =>
    rw [nodes, if_neg he, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      ht, hl, score_split s he]
    ring

end LCTR
