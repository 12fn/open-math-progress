import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Five
open Finset
variable {ι : Type} [Fintype ι]

/-- Recover a nonnegative coefficient even when other coefficients have mixed signs. -/
theorem recover (B : ℤ) (base : 1 ≤ B) (D : ℕ) (e : ι → ℕ) (w : ι → ℤ)
    (budget : 2 * (∑ i, |w i|) < B)
    (nonneg : 0 ≤ ∑ i, if e i = D then w i else 0) :
    (((∑ i, w i * B ^ e i) + B^D / 2) / B^D) % B =
      ∑ i, if e i = D then w i else 0 := by
  let lo := fun i => if e i < D then w i * B ^ e i else 0
  let mid := fun i => if e i = D then w i else 0
  let hi := fun i => if D < e i then w i * B ^ (e i - (D + 1)) else 0
  have split (i) : w i * B ^ e i = lo i + (mid i + hi i * B) * B^D := by
    rcases lt_trichotomy (e i) D with a|a|a
    · simp [lo,mid,hi,a,a.ne,not_lt.mpr a.le]
    · simp [lo,mid,hi,a]
    · simp only [lo,mid,hi,if_neg (not_lt.mpr a.le),if_neg (Ne.symm a.ne),if_pos a,
        zero_add]
      have t : B ^ (e i - (D+1)) * B ^ (D+1) = B ^ e i := by
        rw [← pow_add, Nat.sub_add_cancel a]
      rw [← t, pow_succ]
      ring
  have pos : 0 < B ^ D := pow_pos (by omega) _
  have small : 2 * |∑ i, lo i| < B ^ D := by
    cases D with
    | zero => simp [lo]
    | succ d =>
      have bound (i) : |lo i| ≤ |w i| * B^d := by
        dsimp [lo]
        split
        · rename_i a
          rw [abs_mul,abs_of_nonneg (pow_nonneg (by omega : 0 ≤ B) _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base (Nat.le_of_lt_succ a))
            (abs_nonneg _)
        · rw [abs_zero]
          exact mul_nonneg (abs_nonneg _) (pow_nonneg (by omega) _)
      calc
        _ ≤ 2 * ∑ i, |w i| * B^d := by
          exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => bound i)) (by decide)
        _ = (2 * ∑ i, |w i|) * B^d := by rw [← sum_mul, mul_assoc]
        _ < B * B^d := mul_lt_mul_of_pos_right budget (pow_pos (by omega) _)
        _ = _ := (pow_succ' B d).symm
  have midSmall : (∑ i, mid i) < B := by
    have h : (∑ i, mid i) ≤ ∑ i, |w i| := by
      apply sum_le_sum
      intro i _
      dsimp [mid]
      split
      · exact le_abs_self _
      · exact abs_nonneg _
    change 0 ≤ ∑ i, mid i at nonneg
    omega
  have low : ((∑ i, lo i) + B^D / 2) / B^D = 0 := by
    have a := le_abs_self (∑ i, lo i)
    have b := neg_le_abs (∑ i, lo i)
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [split,sum_add_distrib,← sum_mul]
  rw [add_right_comm, Int.add_mul_ediv_right _ _ pos.ne', low, zero_add,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt nonneg midSmall]

theorem budget5 : 2 * (3^20 * 25^5 * 120^10 : ℤ) < 2^128 := by decide +kernel

#print axioms recover
#print axioms budget5
end Five

namespace Five
open Finset
variable {Rows Proposals : Type} [Fintype Rows] [Fintype Proposals]

/-- Each row configuration forces one vector of column counts.
Multiply the encoding of row configurations by the reversed column encoding. -/
theorem contract (B : ℤ) (base : 1 ≤ B) (D : ℕ)
    (code : Proposals → ℕ) (inject : Function.Injective code)
    (top : ∀ y, code y ≤ D) (target : Rows → Proposals)
    (r : Rows → ℤ) (c : Proposals → ℤ)
    (budget : 2 * (∑ x : Rows × Proposals, |r x.1 * c x.2|) < B)
    (nonneg : 0 ≤ ∑ x, r x * c (target x)) :
    (((∑ x, r x * B ^ code (target x)) * (∑ y, c y * B ^ (D - code y)) + B^D / 2)
      / B^D) % B = ∑ x, r x * c (target x) := by
  classical
  let e := fun z : Rows × Proposals => code (target z.1) + (D - code z.2)
  let w := fun z : Rows × Proposals => r z.1 * c z.2
  have mid : (∑ z, if e z = D then w z else 0) = ∑ x, r x * c (target x) := by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun x => ?_
    have cond (y : Proposals) : e (x,y) = D ↔ target x = y := by
      change code (target x) + (D-code y) = D ↔ _
      rw [← inject.eq_iff]
      have := top y
      omega
    simp only [cond,w]
    rw [sum_ite_eq]
    simp
  have h := recover B base D e w budget (mid.symm ▸ nonneg)
  rw [mid] at h
  have expand : (∑ x, r x * B ^ code (target x)) * (∑ y, c y * B ^ (D - code y))
      = ∑ z, w z * B ^ e z := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [mul_sum]
    refine Fintype.sum_congr _ _ fun y => ?_
    dsimp [w,e]
    rw [pow_add]
    ring
  rwa [expand]

/-- One digit of a mixed-radix expansion. -/
theorem digit_unique {a b x y d : ℕ} (ha : a < d) (hb : b < d)
    (eq : a + d*x = b + d*y) : a = b ∧ x = y := by
  have h := congrArg (· % d) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact ⟨h, Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)⟩

#print axioms contract
#print axioms digit_unique
end Five
