import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace YPanel

abbrev Cell := Nat × Nat
abbrev Copy := Nat × Nat × Bool × Bool × Bool

def cells (c : Copy) : List Cell :=
  let (x,y,swap,down,far) := c
  let coord (u v : Nat) : Cell := if swap then (v,u) else (u,v)
  let r := if down then y+1 else y
  [coord x r, coord (x+1) r, coord (x+2) r, coord (x+3) r, coord (x+4) r,
   coord (x + if far then 3 else 1) (if down then y else y+1)]

def board (W w : Nat) : List Cell :=
  (List.range W).flatMap (fun x =>
    (List.range (if x < w then W else w)).map (fun y => (x,y)))

def solution : List Copy :=
  [ (0,0,false,false,false),
    (1,0,true,false,false),
    (5,0,true,true,false),
    (7,0,true,false,true),
    (11,0,true,true,false),
    (13,0,true,false,true),
    (17,0,true,true,false),
    (19,0,true,false,true),
    (0,24,false,false,false),
    (25,0,true,false,false),
    (27,0,true,true,true),
    (31,0,true,false,false),
    (33,0,true,true,true),
    (37,0,true,false,false),
    (42,0,true,false,true),
    (1,2,false,true,false),
    (1,4,false,false,false),
    (1,22,false,true,false),
    (38,1,true,true,false),
    (40,1,true,false,true),
    (1,45,false,true,false),
    (2,0,false,true,true),
    (6,2,true,false,false),
    (8,2,true,true,true),
    (12,2,true,false,false),
    (17,2,true,false,true),
    (2,24,false,true,true),
    (2,26,false,false,false),
    (27,2,true,false,false),
    (2,31,false,true,false),
    (33,2,true,false,false),
    (41,2,true,true,true),
    (3,2,false,false,true),
    (3,4,false,true,true),
    (3,6,false,false,false),
    (13,3,true,true,false),
    (15,3,true,false,true),
    (3,20,false,true,false),
    (3,22,false,false,true),
    (3,28,false,true,false),
    (3,30,false,false,false),
    (3,33,false,false,true),
    (34,3,true,true,false),
    (36,3,true,false,true),
    (8,4,true,false,false),
    (16,4,true,true,true),
    (4,27,false,false,false),
    (39,4,true,true,false),
    (41,4,true,false,true),
    (5,6,false,true,true),
    (5,8,false,false,true),
    (9,5,true,true,false),
    (11,5,true,false,true),
    (5,30,false,true,true),
    (34,5,true,false,true),
    (5,45,false,false,false),
    (6,0,false,false,false),
    (14,6,true,true,false),
    (16,6,true,false,true),
    (6,24,false,false,false),
    (6,27,false,true,true),
    (6,34,false,true,false),
    (6,36,false,false,true),
    (37,6,true,true,false),
    (39,6,true,false,true),
    (6,43,false,true,false),
    (7,2,false,true,false),
    (7,4,false,false,false),
    (9,7,true,false,false),
    (17,7,true,true,true),
    (7,22,false,true,false),
    (7,26,false,false,true),
    (7,32,false,false,false),
    (7,45,false,true,true),
    (8,0,false,true,true),
    (10,8,true,true,false),
    (12,8,true,false,true),
    (8,24,false,true,true),
    (8,29,false,false,false),
    (8,34,false,false,true),
    (37,8,true,false,false),
    (8,41,false,true,false),
    (8,43,false,false,true),
    (9,2,false,false,true),
    (9,4,false,true,true),
    (9,6,false,false,false),
    (9,8,false,true,false),
    (16,9,true,false,false),
    (9,20,false,true,false),
    (9,22,false,false,true),
    (9,32,false,true,true),
    (9,38,false,true,false),
    (9,40,false,false,false),
    (10,10,false,false,false),
    (11,10,true,false,false),
    (13,10,true,true,true),
    (10,17,false,true,true),
    (10,19,false,false,false),
    (10,29,false,true,true),
    (10,31,false,false,true),
    (10,37,false,false,false),
    (11,6,false,true,true),
    (11,8,false,false,true),
    (11,26,false,true,false),
    (11,28,false,false,true),
    (11,35,false,true,false),
    (11,40,false,true,true),
    (11,45,false,false,false),
    (12,0,false,false,false),
    (12,10,false,true,true),
    (12,12,false,false,false),
    (13,12,true,false,false),
    (12,19,false,true,true),
    (12,24,false,false,false),
    (12,37,false,true,true),
    (12,43,false,true,false),
    (13,2,false,true,false),
    (13,4,false,false,false),
    (13,14,false,true,false),
    (13,16,false,false,false),
    (13,22,false,true,false),
    (13,26,false,false,true),
    (13,33,false,true,false),
    (13,35,false,false,true),
    (13,42,false,false,false),
    (13,45,false,true,true),
    (14,0,false,true,true),
    (14,12,false,true,true),
    (14,20,false,true,true),
    (14,24,false,true,true),
    (29,14,true,true,true),
    (14,39,false,false,false),
    (15,2,false,false,true),
    (15,4,false,true,true),
    (15,6,false,false,false),
    (15,8,false,true,false),
    (15,14,false,false,true),
    (15,16,false,true,true),
    (15,18,false,false,false),
    (15,22,false,false,true),
    (15,42,false,true,true),
    (16,10,false,false,false),
    (27,16,true,true,false),
    (29,16,true,false,true),
    (16,36,false,true,false),
    (16,39,false,true,true),
    (16,41,false,false,true),
    (17,6,false,true,true),
    (17,8,false,false,true),
    (17,18,false,true,true),
    (32,17,true,true,false),
    (17,38,false,false,true),
    (17,43,false,true,true),
    (17,45,false,false,false),
    (18,0,false,false,false),
    (18,10,false,true,true),
    (18,12,false,false,false),
    (18,20,false,false,false),
    (18,24,false,false,true),
    (25,18,true,true,false),
    (27,18,true,false,true),
    (19,2,false,true,false),
    (19,4,false,false,false),
    (19,14,false,true,false),
    (19,16,false,false,false),
    (19,22,false,true,false),
    (30,19,true,true,false),
    (32,19,true,false,true),
    (19,45,false,true,true),
    (20,1,false,false,false),
    (20,12,false,true,true),
    (20,21,false,false,false),
    (25,20,true,false,false),
    (33,20,true,true,true),
    (39,20,true,true,true),
    (21,4,false,true,true),
    (21,6,false,false,false),
    (21,8,false,true,false),
    (21,14,false,false,true),
    (21,16,false,true,true),
    (21,18,false,false,false),
    (26,21,true,true,false),
    (28,21,true,false,true),
    (22,1,false,true,true),
    (22,10,false,false,false),
    (22,21,false,true,true),
    (24,22,true,true,false),
    (29,22,true,true,true),
    (33,22,true,false,false),
    (35,22,true,true,true),
    (39,22,true,false,false),
    (41,22,true,true,true),
    (23,0,false,false,true),
    (23,6,false,true,true),
    (23,8,false,false,true),
    (23,18,false,true,true),
    (23,20,false,false,true),
    (24,2,false,true,true),
    (24,10,false,true,true),
    (24,12,false,false,false),
    (24,22,false,true,true),
    (25,4,false,false,false),
    (25,14,false,true,false),
    (25,16,false,false,false),
    (26,12,false,true,true),
    (27,0,false,true,false),
    (27,4,false,true,true),
    (27,6,false,false,false),
    (27,8,false,true,false),
    (27,14,false,false,true),
    (27,16,false,true,true),
    (27,18,false,false,false),
    (27,20,false,true,false),
    (28,2,false,false,false),
    (28,10,false,false,false),
    (28,22,false,false,false),
    (29,0,false,false,true),
    (29,6,false,true,true),
    (29,8,false,false,true),
    (29,18,false,true,true),
    (29,20,false,false,true),
    (30,3,false,false,false),
    (30,10,false,true,true),
    (30,12,false,false,false),
    (30,22,false,true,true),
    (31,14,false,true,false),
    (31,16,false,false,false),
    (32,3,false,true,true),
    (32,5,false,false,false),
    (32,12,false,true,true),
    (33,0,false,true,false),
    (33,2,false,false,true),
    (6,33,true,true,true),
    (33,14,false,false,true),
    (33,16,false,true,true),
    (33,18,false,false,false),
    (33,20,false,true,false),
    (34,22,false,false,false),
    (35,0,false,false,true),
    (6,35,true,false,false),
    (8,35,true,true,true),
    (35,18,false,true,true),
    (35,20,false,false,true),
    (3,36,true,true,true),
    (36,22,false,true,true),
    (7,37,true,true,false),
    (9,37,true,false,true),
    (37,14,false,true,false),
    (37,16,false,false,false),
    (2,38,true,false,false),
    (10,38,true,true,true),
    (39,0,false,true,false),
    (39,2,false,false,true),
    (3,39,true,true,false),
    (5,39,true,false,true),
    (39,16,false,true,true),
    (39,18,false,false,false),
    (39,20,false,true,false),
    (8,40,true,true,false),
    (10,40,true,false,true),
    (40,22,false,false,false),
    (41,0,false,false,true),
    (3,41,true,false,false),
    (11,41,true,true,true),
    (41,18,false,true,true),
    (41,20,false,false,true),
    (4,42,true,true,false),
    (6,42,true,false,true),
    (42,22,false,true,true),
    (2,43,true,true,false),
    (7,43,true,true,true),
    (11,43,true,false,false),
    (13,43,true,true,true),
    (0,45,true,true,false),
    (2,45,true,false,true),
    (6,45,true,true,false),
    (8,45,true,false,true),
    (12,45,true,true,false),
    (14,45,true,false,true),
    (18,45,true,true,true) ]

def splitAtBit (k : Nat) (c : Cell) : Bool :=
  !(c.1 * 64 + c.2).testBit k

def radix : Nat → List Cell → List Cell
  | 0, l => l
  | k+1, l =>
    radix k (l.filter (splitAtBit k)) ++
    radix k (l.filter (fun c => !(splitAtBit k c)))

theorem radix_perm (k : Nat) (l : List Cell) : (radix k l).Perm l := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [radix]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem panel : ∃ ts : List Copy, ts.length = 280 ∧
    (ts.flatMap cells).Perm (board 47 24) := by
  refine ⟨solution, by decide +kernel, ?_⟩
  have h : radix 12 (solution.flatMap cells) = board 47 24 := by decide +kernel
  rw [← h]
  exact (radix_perm _ _).symm

#print axioms panel


def wt (p : Cell) : ℕ := p.1 % 2 + p.2 % 2
def weight (xs : List Cell) : ℕ := (xs.map wt).sum

theorem wAppend (l r : List Cell) : weight (l ++ r) = weight l + weight r := by
  simp [weight]

theorem wPerm {l r : List Cell} (h : l.Perm r) : weight l = weight r := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp [weight] at *
    exact ih
  | swap x y l => simp [weight]; omega
  | trans _ _ h k => exact h.trans k

theorem wCopy (c : Copy) : weight (cells c) % 4 = 0 := by
  rcases c with ⟨x, y, s, d, f⟩
  have h1 (a : ℕ) : (a+1)%2 = 1 - (a%2) := by omega
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  cases s <;> cases d <;> cases f <;> simp [cells, weight, wt, h1] <;>
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

theorem allCopies (ts : List Copy) :
    (ts.flatMap cells).length = 6 * ts.length ∧ weight (ts.flatMap cells) % 4 = 0 := by
  induction ts with
  | nil => decide
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, wAppend, List.length_cons, ih.1]
    have hc : (cells c).length = 6 := rfl
    have := wCopy c
    omega

def col (x n : ℕ) := (List.range n).map (fun y => (x,y))
def rwgt (a b : ℕ) := (a / 2) * b + a * (b / 2)

theorem colWeight (x n : ℕ) : weight (col x n) = (x%2)*n + n/2 := by
  induction n with
  | zero => simp [col, weight]
  | succ n ih =>
    have h : col x (n+1) = col x n ++ [(x,n)] := by simp [col, List.range_succ]
    rw [h,wAppend,ih, Nat.mul_succ]
    have e : weight [(x,n)] = x%2+n%2 := by simp [weight,wt]
    omega

theorem rwgtSucc (a b : ℕ) : rwgt (a+1) b = rwgt a b + weight (col a b) := by
  unfold rwgt
  have h : (a+1)/2 = a/2 + a%2 := by omega
  rw [h,colWeight]
  ring

def prefixCols (W w n : ℕ) : List Cell :=
  (List.range n).flatMap (fun x => col x (if x < w then W else w))

theorem prefix_eq (W w n : ℕ) :
    (prefixCols W w n).length + min n w * w = min n w * W + n*w ∧
    weight (prefixCols W w n) + rwgt (min n w) w = rwgt (min n w) W + rwgt n w := by
  induction n with
  | zero => simp [prefixCols, weight, rwgt]
  | succ n ih =>
    have h : prefixCols W w (n+1) =
        prefixCols W w n ++ col n (if n < w then W else w) := by
      simp [prefixCols,List.range_succ]
    rw [h,wAppend,List.length_append]
    have len (x d : ℕ) : (col x d).length = d := by simp [col]
    by_cases hn : n < w
    · rw [min_eq_left (by omega : n ≤ w)] at ih
      rw [if_pos hn, len, min_eq_left (by omega : n+1 ≤ w), rwgtSucc, rwgtSucc, Nat.succ_mul,
        Nat.succ_mul]
      omega
    · rw [min_eq_right (by omega : w ≤ n)] at ih
      rw [if_neg hn, len, min_eq_right (by omega : w ≤ n+1), rwgtSucc, Nat.succ_mul]
      omega

def eligible (w W : ℕ) : Bool :=
  decide (0 < w ∧ w < W ∧ 2*w*W ≤ 1674+w*w ∧
          (2*w*W - w*w) % 6 = 0 ∧
          (rwgt w W + rwgt W w) % 4 = rwgt w w % 4)

theorem screen {W w : ℕ} {ts : List Copy} (hw : 0 < w) (hW : w < W)
    (hp : (ts.flatMap cells).Perm (board W w)) (hn : ts.length < 280) :
    w ≤ 40 ∧ W ≤ 840 ∧ eligible w W = true := by
  have h := prefix_eq W w W
  rw [min_eq_right hW.le] at h
  change (ts.flatMap cells).Perm (prefixCols W w W) at hp
  rw [← hp.length_eq, ← wPerm hp] at h
  have ha := allCopies ts
  have he : 2*w*W = 6*ts.length + w*w := by nlinarith [h.1, ha.1]
  have hw2 : w ≤ 40 := by
    by_contra! hg
    nlinarith [Nat.mul_le_mul_left w hW.le]
  have hW2 : W ≤ 840 := by
    have a : (w-1) + 1 = w := by omega
    have b : (W-w) + w = W := by omega
    have bound (x y : ℕ) : 2*(y+(x+1))+(x+1)*(x+1) ≤
        2*(x+1)*(y+(x+1))+1 := by
      nlinarith
    have f := bound (w-1) (W-w)
    rw [a,b] at f
    omega
  refine ⟨hw2,hW2,?_⟩
  unfold eligible
  rw [decide_eq_true_eq]
  omega

def candidates (w : ℕ) : List ℕ := (List.range 841).filter (eligible w)

theorem reduced {W w : ℕ} {ts : List Copy} (hw : 0 < w) (hW : w < W)
    (hp : (ts.flatMap cells).Perm (board W w)) (hn : ts.length < 280) :
    w ∈ List.range 41 ∧ W ∈ candidates w := by
  have h := screen hw hW hp hn
  simp only [candidates, List.mem_filter, List.mem_range]
  exact ⟨by omega, by omega, h.2.2⟩

def required : List (List ℕ) := (List.range 41).map candidates

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
theorem explicit_cases : required = [
  [],
  [],
  [4, 10, 16, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 88, 94, 100, 106, 112, 118, 124, 130, 136, 142, 148, 154, 160, 166, 172, 178, 184, 190, 196, 202, 208, 214, 220, 226, 232, 238, 244, 250, 256, 262, 268, 274, 280, 286, 292, 298, 304, 310, 316, 322, 328, 334, 340, 346, 352, 358, 364, 370, 376, 382, 388, 394, 400, 406, 412, 418],
  [],
  [5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47, 50, 53, 56, 59, 62, 65, 68, 71, 74, 77, 80, 83, 86, 89, 92, 95, 98, 101, 104, 107, 110, 113, 116, 119, 122, 125, 128, 131, 134, 137, 140, 143, 146, 149, 152, 155, 158, 161, 164, 167, 170, 173, 176, 179, 182, 185, 188, 191, 194, 197, 200, 203, 206, 209],
  [],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142],
  [],
  [10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46, 49, 52, 55, 58, 61, 64, 67, 70, 73, 76, 79, 82, 85, 88, 91, 94, 97, 100, 103, 106],
  [],
  [14, 20, 26, 32, 38, 44, 50, 56, 62, 68, 74, 80, 86],
  [],
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75],
  [],
  [16, 22, 28, 34, 40, 46, 52, 58, 64],
  [],
  [17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47, 50, 53, 56, 59],
  [],
  [20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54],
  [],
  [22, 25, 28, 31, 34, 37, 40, 43, 46, 49],
  [],
  [26, 32, 38, 44],
  [],
  [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
  [],
  [28, 34, 40],
  [],
  [29, 32, 35, 38, 41],
  [],
  [32, 34, 36, 38, 40, 42],
  [],
  [34, 37, 40],
  [],
  [38],
  [],
  [37, 38, 39, 40, 41],
  [],
  [40],
  [],
  []
  ] := by decide +kernel

theorem count_cases : required.flatten.length = 418 := by
  rw [explicit_cases]
  decide +kernel

theorem conditional_minimum
    (exclusions : ∀ w ∈ List.range 41, ∀ W ∈ candidates w, ∀ ts : List Copy,
      ¬(ts.flatMap cells).Perm (board W w))
    {w W : ℕ} (hw : 0 < w) (hW : w < W) (ts : List Copy)
    (hp : (ts.flatMap cells).Perm (board W w)) : 280 ≤ ts.length := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := reduced hw hW hp hn
  exact exclusions w ha W hb ts hp

#print axioms reduced
#print axioms explicit_cases
#print axioms count_cases
#print axioms conditional_minimum

end YPanel
