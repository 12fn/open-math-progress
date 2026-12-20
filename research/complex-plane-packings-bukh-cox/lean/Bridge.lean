import Complete
import Existence
namespace Plane
open Complex Lift
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def readZ (x : Lift.I → ℝ) : Fin 4 → V5 :=
  ![![⟨x 2,x 3⟩, ⟨x 4,x 5⟩, ⟨x 6,x 7⟩, ⟨x 8,x 9⟩, ⟨x 10,x 11⟩, ⟨x 12,x 13⟩, ⟨x 14,x 15⟩, ⟨x 16,x 17⟩, ⟨x 18,x 19⟩, ⟨x 20,x 21⟩], ![⟨x 22,x 23⟩, ⟨x 24,x 25⟩, ⟨x 26,x 27⟩, ⟨x 28,x 29⟩, ⟨x 30,x 31⟩, ⟨x 32,x 33⟩, ⟨x 34,x 35⟩, ⟨x 36,x 37⟩, ⟨x 38,x 39⟩, ⟨x 40,x 41⟩], ![⟨x 42,x 43⟩, ⟨x 44,x 45⟩, ⟨x 46,x 47⟩, ⟨x 48,x 49⟩, ⟨x 50,x 51⟩, ⟨x 52,x 53⟩, ⟨x 54,x 55⟩, ⟨x 56,x 57⟩, ⟨x 58,x 59⟩, ⟨x 60,x 61⟩], ![⟨x 62,x 63⟩, ⟨x 64,x 65⟩, ⟨x 66,x 67⟩, ⟨x 68,x 69⟩, ⟨x 70,x 71⟩, ⟨x 72,x 73⟩, ⟨x 74,x 75⟩, ⟨x 76,x 77⟩, ⟨x 78,x 79⟩, ⟨x 80,x 81⟩]]
@[local simp] theorem coord00 (x : Lift.I → ℝ) : readZ x 0 0 = ⟨x 2,x 3⟩ := rfl
@[local simp] theorem coord01 (x : Lift.I → ℝ) : readZ x 0 1 = ⟨x 4,x 5⟩ := rfl
@[local simp] theorem coord02 (x : Lift.I → ℝ) : readZ x 0 2 = ⟨x 6,x 7⟩ := rfl
@[local simp] theorem coord03 (x : Lift.I → ℝ) : readZ x 0 3 = ⟨x 8,x 9⟩ := rfl
@[local simp] theorem coord04 (x : Lift.I → ℝ) : readZ x 0 4 = ⟨x 10,x 11⟩ := rfl
@[local simp] theorem coord05 (x : Lift.I → ℝ) : readZ x 0 5 = ⟨x 12,x 13⟩ := rfl
@[local simp] theorem coord06 (x : Lift.I → ℝ) : readZ x 0 6 = ⟨x 14,x 15⟩ := rfl
@[local simp] theorem coord07 (x : Lift.I → ℝ) : readZ x 0 7 = ⟨x 16,x 17⟩ := rfl
@[local simp] theorem coord08 (x : Lift.I → ℝ) : readZ x 0 8 = ⟨x 18,x 19⟩ := rfl
@[local simp] theorem coord09 (x : Lift.I → ℝ) : readZ x 0 9 = ⟨x 20,x 21⟩ := rfl
@[local simp] theorem coord10 (x : Lift.I → ℝ) : readZ x 1 0 = ⟨x 22,x 23⟩ := rfl
@[local simp] theorem coord11 (x : Lift.I → ℝ) : readZ x 1 1 = ⟨x 24,x 25⟩ := rfl
@[local simp] theorem coord12 (x : Lift.I → ℝ) : readZ x 1 2 = ⟨x 26,x 27⟩ := rfl
@[local simp] theorem coord13 (x : Lift.I → ℝ) : readZ x 1 3 = ⟨x 28,x 29⟩ := rfl
@[local simp] theorem coord14 (x : Lift.I → ℝ) : readZ x 1 4 = ⟨x 30,x 31⟩ := rfl
@[local simp] theorem coord15 (x : Lift.I → ℝ) : readZ x 1 5 = ⟨x 32,x 33⟩ := rfl
@[local simp] theorem coord16 (x : Lift.I → ℝ) : readZ x 1 6 = ⟨x 34,x 35⟩ := rfl
@[local simp] theorem coord17 (x : Lift.I → ℝ) : readZ x 1 7 = ⟨x 36,x 37⟩ := rfl
@[local simp] theorem coord18 (x : Lift.I → ℝ) : readZ x 1 8 = ⟨x 38,x 39⟩ := rfl
@[local simp] theorem coord19 (x : Lift.I → ℝ) : readZ x 1 9 = ⟨x 40,x 41⟩ := rfl
@[local simp] theorem coord20 (x : Lift.I → ℝ) : readZ x 2 0 = ⟨x 42,x 43⟩ := rfl
@[local simp] theorem coord21 (x : Lift.I → ℝ) : readZ x 2 1 = ⟨x 44,x 45⟩ := rfl
@[local simp] theorem coord22 (x : Lift.I → ℝ) : readZ x 2 2 = ⟨x 46,x 47⟩ := rfl
@[local simp] theorem coord23 (x : Lift.I → ℝ) : readZ x 2 3 = ⟨x 48,x 49⟩ := rfl
@[local simp] theorem coord24 (x : Lift.I → ℝ) : readZ x 2 4 = ⟨x 50,x 51⟩ := rfl
@[local simp] theorem coord25 (x : Lift.I → ℝ) : readZ x 2 5 = ⟨x 52,x 53⟩ := rfl
@[local simp] theorem coord26 (x : Lift.I → ℝ) : readZ x 2 6 = ⟨x 54,x 55⟩ := rfl
@[local simp] theorem coord27 (x : Lift.I → ℝ) : readZ x 2 7 = ⟨x 56,x 57⟩ := rfl
@[local simp] theorem coord28 (x : Lift.I → ℝ) : readZ x 2 8 = ⟨x 58,x 59⟩ := rfl
@[local simp] theorem coord29 (x : Lift.I → ℝ) : readZ x 2 9 = ⟨x 60,x 61⟩ := rfl
@[local simp] theorem coord30 (x : Lift.I → ℝ) : readZ x 3 0 = ⟨x 62,x 63⟩ := rfl
@[local simp] theorem coord31 (x : Lift.I → ℝ) : readZ x 3 1 = ⟨x 64,x 65⟩ := rfl
@[local simp] theorem coord32 (x : Lift.I → ℝ) : readZ x 3 2 = ⟨x 66,x 67⟩ := rfl
@[local simp] theorem coord33 (x : Lift.I → ℝ) : readZ x 3 3 = ⟨x 68,x 69⟩ := rfl
@[local simp] theorem coord34 (x : Lift.I → ℝ) : readZ x 3 4 = ⟨x 70,x 71⟩ := rfl
@[local simp] theorem coord35 (x : Lift.I → ℝ) : readZ x 3 5 = ⟨x 72,x 73⟩ := rfl
@[local simp] theorem coord36 (x : Lift.I → ℝ) : readZ x 3 6 = ⟨x 74,x 75⟩ := rfl
@[local simp] theorem coord37 (x : Lift.I → ℝ) : readZ x 3 7 = ⟨x 76,x 77⟩ := rfl
@[local simp] theorem coord38 (x : Lift.I → ℝ) : readZ x 3 8 = ⟨x 78,x 79⟩ := rfl
@[local simp] theorem coord39 (x : Lift.I → ℝ) : readZ x 3 9 = ⟨x 80,x 81⟩ := rfl
variable (x : Lift.I → ℝ) (hx : x 0 = 1)
    (H : ∀ j, bil x x (system j) = 0)
include hx H

theorem sqrtRow : x 1 ^ 2 = 3 := by
  have e : bil x x [(1,1,1),(-3,0,0)] = 0 := H 0
  norm_num [bil,hx] at e
  nlinarith


theorem g000 : B0 (readZ x 0) (readZ x 0) = h 0 (x 1) 0 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 2, 2), (6, 3, 3), (6, 18, 18), (6, 19, 19), (6, 20, 20), (6, 21, 21), (-9, 0, 0), (3, 0, 1)] = 0 := H 1
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g001 : B0 (readZ x 0) (readZ x 1) = h 0 (x 1) 0 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 2, 22), (6, 3, 23), (6, 18, 38), (6, 19, 39), (6, 20, 40), (6, 21, 41), (3, 0, 0), (-3, 0, 1)] = 0 := H 2
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 2, 23), (-1, 3, 22), (1, 18, 39), (-1, 19, 38), (1, 20, 41), (-1, 21, 40)] = 0 := H 3
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g002 : B0 (readZ x 0) (readZ x 2) = h 0 (x 1) 0 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 2, 42), (6, 3, 43), (6, 18, 58), (6, 19, 59), (6, 20, 60), (6, 21, 61), (3, 0, 0), (-3, 0, 1)] = 0 := H 4
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 2, 43), (-1, 3, 42), (1, 18, 59), (-1, 19, 58), (1, 20, 61), (-1, 21, 60)] = 0 := H 5
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g011 : B0 (readZ x 1) (readZ x 1) = h 0 (x 1) 1 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 22, 22), (6, 23, 23), (6, 38, 38), (6, 39, 39), (6, 40, 40), (6, 41, 41), (-7, 0, 0), (1, 0, 1)] = 0 := H 6
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g012 : B0 (readZ x 1) (readZ x 2) = h 0 (x 1) 1 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 22, 42), (6, 23, 43), (6, 38, 58), (6, 39, 59), (6, 40, 60), (6, 41, 61), (-1, 0, 0), (1, 0, 1)] = 0 := H 7
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 22, 43), (-1, 23, 42), (1, 38, 59), (-1, 39, 58), (1, 40, 61), (-1, 41, 60)] = 0 := H 8
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g022 : B0 (readZ x 2) (readZ x 2) = h 0 (x 1) 2 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 42, 42), (6, 43, 43), (6, 58, 58), (6, 59, 59), (6, 60, 60), (6, 61, 61), (-7, 0, 0), (1, 0, 1)] = 0 := H 9
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B0,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem dep00 : readZ x 1 0 + readZ x 2 0 + readZ x 3 0 = x 1 * readZ x 0 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 22), (1, 0, 42), (1, 0, 62), (-1, 1, 2)] = 0 := H 10
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 23), (1, 0, 43), (1, 0, 63), (-1, 1, 3)] = 0 := H 11
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem dep08 : readZ x 1 8 + readZ x 2 8 + readZ x 3 8 = x 1 * readZ x 0 8 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 38), (1, 0, 58), (1, 0, 78), (-1, 1, 18)] = 0 := H 12
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 39), (1, 0, 59), (1, 0, 79), (-1, 1, 19)] = 0 := H 13
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem dep09 : readZ x 1 9 + readZ x 2 9 + readZ x 3 9 = x 1 * readZ x 0 9 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 40), (1, 0, 60), (1, 0, 80), (-1, 1, 20)] = 0 := H 14
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 41), (1, 0, 61), (1, 0, 81), (-1, 1, 21)] = 0 := H 15
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem g100 : B1 (readZ x 0) (readZ x 0) = h 1 (x 1) 0 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 4, 4), (6, 5, 5), (6, 6, 6), (6, 7, 7), (6, 10, 10), (6, 11, 11), (6, 12, 12), (6, 13, 13), (-6, 0, 0)] = 0 := H 16
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g101 : B1 (readZ x 0) (readZ x 1) = h 1 (x 1) 0 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 4, 24), (6, 5, 25), (6, 6, 26), (6, 7, 27), (6, 10, 30), (6, 11, 31), (6, 12, 32), (6, 13, 33)] = 0 := H 17
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 4, 25), (-1, 5, 24), (1, 6, 27), (-1, 7, 26), (1, 10, 31), (-1, 11, 30), (1, 12, 33), (-1, 13, 32)] = 0 := H 18
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g102 : B1 (readZ x 0) (readZ x 2) = h 1 (x 1) 0 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 4, 44), (6, 5, 45), (6, 6, 46), (6, 7, 47), (6, 10, 50), (6, 11, 51), (6, 12, 52), (6, 13, 53)] = 0 := H 19
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 4, 45), (-1, 5, 44), (1, 6, 47), (-1, 7, 46), (1, 10, 51), (-1, 11, 50), (1, 12, 53), (-1, 13, 52)] = 0 := H 20
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g103 : B1 (readZ x 0) (readZ x 3) = h 1 (x 1) 0 3 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 4, 64), (6, 5, 65), (6, 6, 66), (6, 7, 67), (6, 10, 70), (6, 11, 71), (6, 12, 72), (6, 13, 73)] = 0 := H 21
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 4, 65), (-1, 5, 64), (1, 6, 67), (-1, 7, 66), (1, 10, 71), (-1, 11, 70), (1, 12, 73), (-1, 13, 72)] = 0 := H 22
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g111 : B1 (readZ x 1) (readZ x 1) = h 1 (x 1) 1 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 24, 24), (6, 25, 25), (6, 26, 26), (6, 27, 27), (6, 30, 30), (6, 31, 31), (6, 32, 32), (6, 33, 33), (-10, 0, 0), (2, 0, 1)] = 0 := H 23
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g112 : B1 (readZ x 1) (readZ x 2) = h 1 (x 1) 1 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 24, 44), (6, 25, 45), (6, 26, 46), (6, 27, 47), (6, 30, 50), (6, 31, 51), (6, 32, 52), (6, 33, 53), (-4, 0, 0), (2, 0, 1)] = 0 := H 24
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 24, 45), (-1, 25, 44), (1, 26, 47), (-1, 27, 46), (1, 30, 51), (-1, 31, 50), (1, 32, 53), (-1, 33, 52)] = 0 := H 25
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g113 : B1 (readZ x 1) (readZ x 3) = h 1 (x 1) 1 3 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 24, 64), (6, 25, 65), (6, 26, 66), (6, 27, 67), (6, 30, 70), (6, 31, 71), (6, 32, 72), (6, 33, 73), (-4, 0, 0), (2, 0, 1)] = 0 := H 26
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 24, 65), (-1, 25, 64), (1, 26, 67), (-1, 27, 66), (1, 30, 71), (-1, 31, 70), (1, 32, 73), (-1, 33, 72)] = 0 := H 27
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g122 : B1 (readZ x 2) (readZ x 2) = h 1 (x 1) 2 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 44, 44), (6, 45, 45), (6, 46, 46), (6, 47, 47), (6, 50, 50), (6, 51, 51), (6, 52, 52), (6, 53, 53), (-10, 0, 0), (2, 0, 1)] = 0 := H 28
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g123 : B1 (readZ x 2) (readZ x 3) = h 1 (x 1) 2 3 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 44, 64), (6, 45, 65), (6, 46, 66), (6, 47, 67), (6, 50, 70), (6, 51, 71), (6, 52, 72), (6, 53, 73), (-4, 0, 0), (2, 0, 1)] = 0 := H 29
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 44, 65), (-1, 45, 64), (1, 46, 67), (-1, 47, 66), (1, 50, 71), (-1, 51, 70), (1, 52, 73), (-1, 53, 72)] = 0 := H 30
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g133 : B1 (readZ x 3) (readZ x 3) = h 1 (x 1) 3 3 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 64, 64), (6, 65, 65), (6, 66, 66), (6, 67, 67), (6, 70, 70), (6, 71, 71), (6, 72, 72), (6, 73, 73), (-10, 0, 0), (2, 0, 1)] = 0 := H 31
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B1,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g200 : B2 (readZ x 0) (readZ x 0) = h 2 (x 1) 0 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 8, 8), (6, 9, 9), (6, 14, 14), (6, 15, 15), (6, 16, 16), (6, 17, 17), (-6, 0, 0)] = 0 := H 32
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g201 : B2 (readZ x 0) (readZ x 1) = h 2 (x 1) 0 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 8, 28), (6, 9, 29), (6, 14, 34), (6, 15, 35), (6, 16, 36), (6, 17, 37)] = 0 := H 33
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 8, 29), (-1, 9, 28), (1, 14, 35), (-1, 15, 34), (1, 16, 37), (-1, 17, 36)] = 0 := H 34
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g202 : B2 (readZ x 0) (readZ x 2) = h 2 (x 1) 0 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 8, 48), (6, 9, 49), (6, 14, 54), (6, 15, 55), (6, 16, 56), (6, 17, 57)] = 0 := H 35
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 8, 49), (-1, 9, 48), (1, 14, 55), (-1, 15, 54), (1, 16, 57), (-1, 17, 56)] = 0 := H 36
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g211 : B2 (readZ x 1) (readZ x 1) = h 2 (x 1) 1 1 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 28, 28), (6, 29, 29), (6, 34, 34), (6, 35, 35), (6, 36, 36), (6, 37, 37), (-4, 0, 0)] = 0 := H 37
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem g212 : B2 (readZ x 1) (readZ x 2) = h 2 (x 1) 1 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 28, 48), (6, 29, 49), (6, 34, 54), (6, 35, 55), (6, 36, 56), (6, 37, 57), (2, 0, 0)] = 0 := H 38
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    have e : bil x x [(1, 28, 49), (-1, 29, 48), (1, 34, 55), (-1, 35, 54), (1, 36, 57), (-1, 37, 56)] = 0 := H 39
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination e
theorem g222 : B2 (readZ x 2) (readZ x 2) = h 2 (x 1) 2 2 := by
  apply Complex.ext
  ·
    have e : bil x x [(6, 48, 48), (6, 49, 49), (6, 54, 54), (6, 55, 55), (6, 56, 56), (6, 57, 57), (-4, 0, 0)] = 0 := H 40
    norm_num [bil,hx] at e
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linear_combination e/6
  ·
    simp +decide [h,c,t,B2,Matrix.cons_val,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
theorem dep23 : readZ x 1 3 + readZ x 2 3 + readZ x 3 3 = 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 28), (1, 0, 48), (1, 0, 68)] = 0 := H 41
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 29), (1, 0, 49), (1, 0, 69)] = 0 := H 42
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem dep26 : readZ x 1 6 + readZ x 2 6 + readZ x 3 6 = 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 34), (1, 0, 54), (1, 0, 74)] = 0 := H 43
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 35), (1, 0, 55), (1, 0, 75)] = 0 := H 44
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem dep27 : readZ x 1 7 + readZ x 2 7 + readZ x 3 7 = 0 := by
  apply Complex.ext
  ·
    have e : bil x x [(1, 0, 36), (1, 0, 56), (1, 0, 76)] = 0 := H 45
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
  ·
    have e : bil x x [(1, 0, 37), (1, 0, 57), (1, 0, 77)] = 0 := H 46
    norm_num [bil,hx] at e
    simp [Complex.mul_re,Complex.mul_im]
    linear_combination e
theorem simple0 (hp : x 2 ≠ 0) : simple5 (readZ x 0) := by
  refine ⟨fun h => hp (congrArg Complex.re h), ?_, ?_, ?_⟩
  · apply Complex.ext
    ·
      have e : bil x x [(1, 2, 16), (-1, 3, 17), (-1, 4, 12), (1, 5, 13), (1, 6, 10), (-1, 7, 11)] = 0 := H 47
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 2, 17), (1, 3, 16), (-1, 4, 13), (-1, 5, 12), (1, 6, 11), (1, 7, 10)] = 0 := H 48
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 2, 18), (-1, 3, 19), (-1, 4, 14), (1, 5, 15), (1, 8, 10), (-1, 9, 11)] = 0 := H 49
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 2, 19), (1, 3, 18), (-1, 4, 15), (-1, 5, 14), (1, 8, 11), (1, 9, 10)] = 0 := H 50
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 2, 20), (-1, 3, 21), (-1, 6, 14), (1, 7, 15), (1, 8, 12), (-1, 9, 13)] = 0 := H 51
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 2, 21), (1, 3, 20), (-1, 6, 15), (-1, 7, 14), (1, 8, 13), (1, 9, 12)] = 0 := H 52
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
theorem simple1 (hp : x 22 ≠ 0) : simple5 (readZ x 1) := by
  refine ⟨fun h => hp (congrArg Complex.re h), ?_, ?_, ?_⟩
  · apply Complex.ext
    ·
      have e : bil x x [(1, 22, 36), (-1, 23, 37), (-1, 24, 32), (1, 25, 33), (1, 26, 30), (-1, 27, 31)] = 0 := H 53
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 22, 37), (1, 23, 36), (-1, 24, 33), (-1, 25, 32), (1, 26, 31), (1, 27, 30)] = 0 := H 54
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 22, 38), (-1, 23, 39), (-1, 24, 34), (1, 25, 35), (1, 28, 30), (-1, 29, 31)] = 0 := H 55
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 22, 39), (1, 23, 38), (-1, 24, 35), (-1, 25, 34), (1, 28, 31), (1, 29, 30)] = 0 := H 56
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 22, 40), (-1, 23, 41), (-1, 26, 34), (1, 27, 35), (1, 28, 32), (-1, 29, 33)] = 0 := H 57
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 22, 41), (1, 23, 40), (-1, 26, 35), (-1, 27, 34), (1, 28, 33), (1, 29, 32)] = 0 := H 58
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
theorem simple2 (hp : x 42 ≠ 0) : simple5 (readZ x 2) := by
  refine ⟨fun h => hp (congrArg Complex.re h), ?_, ?_, ?_⟩
  · apply Complex.ext
    ·
      have e : bil x x [(1, 42, 56), (-1, 43, 57), (-1, 44, 52), (1, 45, 53), (1, 46, 50), (-1, 47, 51)] = 0 := H 59
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 42, 57), (1, 43, 56), (-1, 44, 53), (-1, 45, 52), (1, 46, 51), (1, 47, 50)] = 0 := H 60
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 42, 58), (-1, 43, 59), (-1, 44, 54), (1, 45, 55), (1, 48, 50), (-1, 49, 51)] = 0 := H 61
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 42, 59), (1, 43, 58), (-1, 44, 55), (-1, 45, 54), (1, 48, 51), (1, 49, 50)] = 0 := H 62
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 42, 60), (-1, 43, 61), (-1, 46, 54), (1, 47, 55), (1, 48, 52), (-1, 49, 53)] = 0 := H 63
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 42, 61), (1, 43, 60), (-1, 46, 55), (-1, 47, 54), (1, 48, 53), (1, 49, 52)] = 0 := H 64
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
theorem simple3 (hp : x 62 ≠ 0) : simple5 (readZ x 3) := by
  refine ⟨fun h => hp (congrArg Complex.re h), ?_, ?_, ?_⟩
  · apply Complex.ext
    ·
      have e : bil x x [(1, 62, 76), (-1, 63, 77), (-1, 64, 72), (1, 65, 73), (1, 66, 70), (-1, 67, 71)] = 0 := H 65
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 62, 77), (1, 63, 76), (-1, 64, 73), (-1, 65, 72), (1, 66, 71), (1, 67, 70)] = 0 := H 66
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 62, 78), (-1, 63, 79), (-1, 64, 74), (1, 65, 75), (1, 68, 70), (-1, 69, 71)] = 0 := H 67
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 62, 79), (1, 63, 78), (-1, 64, 75), (-1, 65, 74), (1, 68, 71), (1, 69, 70)] = 0 := H 68
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
  · apply Complex.ext
    ·
      have e : bil x x [(1, 62, 80), (-1, 63, 81), (-1, 66, 74), (1, 67, 75), (1, 68, 72), (-1, 69, 73)] = 0 := H 69
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
    ·
      have e : bil x x [(1, 62, 81), (1, 63, 80), (-1, 66, 75), (-1, 67, 74), (1, 68, 73), (1, 69, 72)] = 0 := H 70
      norm_num [bil,hx] at e
      simp [Complex.mul_re,Complex.mul_im]
      linear_combination e
end Plane
