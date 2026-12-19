import Tower
import Mathlib.Data.Int.ModEq

/-! Certified evaluation of integer polynomials with a bound against carries. -/
namespace Tower.Packed
open Polynomial

def base : ℤ := 2^1024
def modulus : ℤ := base^72

private theorem reduce (x : ℤ) : x ≡ x % modulus [ZMOD modulus] := by
  change x % modulus = x % modulus % modulus
  rw [Int.emod_emod]

noncomputable section

/-- The bound controls coefficient growth on multiplication by this polynomial. -/
structure Expr where
  poly : ℤ[X]
  val : ℤ
  size : ℕ
  ev : poly.eval base ≡ val [ZMOD modulus]
  bound (p : ℤ[X]) (b : ℕ) (hp : ∀ n, (p.coeff n).natAbs ≤ b) :
    ∀ n, ((poly*p).coeff n).natAbs ≤ size * b

def scalar (x : ℤ) : Expr where
  poly := C x
  val := x
  size := x.natAbs
  ev := by rw [eval_C]
  bound p b hp n := by
    rw [coeff_C_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hp n)

def shift (n : ℕ) : Expr where
  poly := X^n
  val := base^n
  size := 1
  ev := by rw [eval_pow, eval_X]
  bound p b hp d := by
    rw [coeff_X_pow_mul', one_mul]
    split
    · exact hp _
    · simp

def plus (x y : Expr) : Expr where
  poly := x.poly + y.poly
  val := x.val + y.val
  size := x.size + y.size
  ev := by rw [eval_add]; exact x.ev.add y.ev
  bound p b hp n := by
    rw [add_mul, coeff_add, add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (x.bound _ _ hp n) (y.bound _ _ hp n))

def minus (x y : Expr) : Expr where
  poly := x.poly - y.poly
  val := x.val - y.val
  size := x.size + y.size
  ev := by rw [eval_sub]; exact x.ev.sub y.ev
  bound p b hp n := by
    rw [sub_mul, coeff_sub, add_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (x.bound _ _ hp n) (y.bound _ _ hp n))

def times (x y : Expr) : Expr where
  poly := x.poly * y.poly
  val := (x.val * y.val) % modulus
  size := x.size * y.size
  ev := by rw [eval_mul]; exact (x.ev.mul y.ev).trans (reduce _)
  bound p b hp n := by
    rw [mul_assoc, mul_assoc]
    exact x.bound _ _ (y.bound _ _ hp) n

private theorem unpack {B : ℤ} (hB : B ≠ 0) (m : ℕ) (v : ℕ → ℤ)
    (small : ∀ n, (v n).natAbs < B.natAbs)
    (eq : B^m ∣ ∑ i ∈ Finset.range m, v i * B^i) : ∀ i < m, v i = 0 := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    let u := ∑ j ∈ Finset.range m, v (j+1) * B^j
    have e : B^m * B ∣ u * B + v 0 := by
      rw [pow_succ, Finset.sum_range_succ'] at eq
      unfold u
      rw [Finset.sum_mul]
      simpa only [pow_succ, mul_assoc, pow_zero, mul_one] using eq
    have hd : B ∣ u * B + v 0 := (dvd_mul_left _ _).trans e
    have h0 : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (by simpa using dvd_sub hd (dvd_mul_left B u)) (small 0)
    rw [h0,add_zero] at e
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => v (j+1)) (fun j => small _) ((mul_dvd_mul_iff_right hB).mp e)
        i (by omega)

theorem vanishing (x : Expr) (sm : x.size < base.natAbs) (eq : x.val = 0) :
    ∀ n < 72, x.poly.coeff n = 0 := by
  apply unpack (B := base) (by decide +kernel)
  · intro n
    have h := x.bound 1 1 (by intro j; rw [coeff_one]; split <;> decide) n
    rw [mul_one,mul_one] at h
    exact h.trans_lt sm
  · have h := x.ev
    rw [eq,Int.modEq_zero_iff_dvd] at h
    have step := eval_eq_sum_range' (p := x.poly)
      (show x.poly.natDegree < 72 + x.poly.natDegree by omega) base
    rw [step, Finset.sum_range_add] at h
    have tail : modulus ∣ ∑ i ∈ Finset.range x.poly.natDegree,
        x.poly.coeff (72+i) * base^(72+i) := by
      apply Finset.dvd_sum
      intro i _
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 72 ≤ 72+i)) _
    have := dvd_sub h tail
    rw [add_sub_cancel_right] at this
    exact this

end
end Tower.Packed

