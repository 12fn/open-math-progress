import Mathlib

namespace Witness
abbrev Quad := ℕ × ℕ × ℕ × ℕ
def columns : List Quad := [
  (0,1,3,7),
  (1,1,6,6),
  (1,7,3,8),
  (1,5,7,8),
  (1,1,0,1),
  (1,4,1,1),
  (0,1,7,1),
  (1,3,4,7),
  (7,0,1,3),
  (6,1,1,6),
  (8,1,7,3),
  (8,1,5,7),
  (1,1,1,0),
  (1,1,4,1),
  (1,0,1,7),
  (7,1,3,4),
  (3,7,0,1),
  (6,6,1,1),
  (3,8,1,7),
  (7,8,1,5),
  (0,1,1,1),
  (1,1,1,4),
  (7,1,0,1),
  (4,7,1,3),
  (1,3,7,0),
  (1,6,6,1),
  (7,3,8,1),
  (5,7,8,1),
  (1,0,1,1),
  (4,1,1,1)]

def re (x y : ℕ) := x % 3 * (y % 3) + 2 * (x / 3) * (y / 3)
def im (x y : ℕ) := x % 3 * (y / 3) + x / 3 * (y % 3)
def hit (x y : Quad) :=
  let (a,b,c,d) := x
  let (p,q,r,s) := y
  (re a p + re b q + re c r + re d s) % 3 == 0 &&
  (im a p + im b q + im c r + im d s) % 3 == 0

abbrev test (x : Quad) := columns.countP (hit x) ≤ 6
def ok (x : Quad) := (x == (0,0,0,0)) || decide (test x)
def digit := [0,1,2,3,4,5,6,7,8]
def sweep (a : ℕ) := digit.all fun b => digit.all fun c => digit.all fun d => ok (a,b,c,d)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
lemma length30 : columns.length = 30 := by decide +kernel

theorem good1 : sweep 1 = true := by decide +kernel

theorem good0 : sweep 0 = true := by decide +kernel

theorem good2 : sweep 2 = true := by decide +kernel

theorem good3 : sweep 3 = true := by decide +kernel

theorem good4 : sweep 4 = true := by decide +kernel

theorem good5 : sweep 5 = true := by decide +kernel

theorem good6 : sweep 6 = true := by decide +kernel

theorem good7 : sweep 7 = true := by decide +kernel

theorem good8 : sweep 8 = true := by decide +kernel

lemma checked (a b c d : Fin 9) :
    (a.val,b.val,c.val,d.val) ≠ ((0,0,0,0) : Quad) →
    test (a.val,b.val,c.val,d.val) := by
  have h : sweep a = true := by
    fin_cases a
    · exact good0
    · exact good1
    · exact good2
    · exact good3
    · exact good4
    · exact good5
    · exact good6
    · exact good7
    · exact good8
  have mem (i : Fin 9) : i.val ∈ digit := by fin_cases i <;> decide
  unfold sweep at h
  simp only [List.all_eq_true] at h
  specialize h b (mem b) c (mem c) d (mem d)
  intro hn
  simpa [ok,hn] using h

#print axioms checked
end Witness
