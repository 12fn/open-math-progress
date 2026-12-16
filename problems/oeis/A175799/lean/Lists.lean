import Mathlib

namespace PiPrefix
namespace Coeffs

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: add as bs

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => add (b.map (a*·)) (0 :: mul as b)

noncomputable def value (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: as => a + z * value z as

def mass (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

theorem value_add (z : ℂ) (a b : List ℤ) : value z (add a b) = value z a + value z b := by
  induction a generalizing b with
  | nil => simp [add, value]
  | cons x xs ih =>
    cases b with
    | nil => simp [add, value]
    | cons y ys => simp [add, value, ih]; ring

theorem value_scale (z : ℂ) (a : ℤ) (l : List ℤ) :
    value z (l.map (a*·)) = a * value z l := by
  induction l with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih]; ring

theorem value_mul (z : ℂ) (a b : List ℤ) : value z (mul a b) = value z a * value z b := by
  induction a with
  | nil => simp [mul, value]
  | cons x xs ih => simp [mul, value_add, value_scale, value, ih]; ring

theorem value_append (z : ℂ) (a b : List ℤ) :
    value z (a ++ b) = value z a + z ^ a.length * value z b := by
  induction a with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, pow_succ]; ring

theorem int_norm (a : ℤ) : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem norm_value_le (z : ℂ) (hz : ‖z‖ ≤ 1) (l : List ℤ) : ‖value z l‖ ≤ mass l := by
  induction l with
  | nil => simp [value, mass]
  | cons x xs ih =>
    have h : ‖z‖ * ‖value z xs‖ ≤ (mass xs : ℝ) := by
      simpa using mul_le_mul hz ih (norm_nonneg _) zero_le_one
    calc
      _ ≤ ‖(x : ℂ)‖ + ‖z * value z xs‖ := norm_add_le ..
      _ ≤ _ := by simpa [mass, int_norm, norm_mul] using add_le_add_left h (x.natAbs : ℝ)

def margin (l : List ℤ) : ℤ := ((l.headD 0).natAbs : ℤ) - mass l.tail

theorem margin_le (z : ℂ) (hz : ‖z‖ ≤ 1) (l : List ℤ) : (margin l : ℝ) ≤ ‖value z l‖ := by
  cases l with
  | nil => simp [margin, mass, value]
  | cons x xs =>
    have h := norm_add_le (value z (x :: xs)) (-(z*value z xs))
    simp only [value, add_neg_cancel_right, norm_neg, norm_mul, int_norm] at h
    have h' := mul_le_mul hz (norm_value_le z hz xs) (norm_nonneg _) zero_le_one
    change (((x.natAbs : ℤ) - (mass xs : ℤ) : ℤ) : ℝ) ≤ ‖(x : ℂ) + z * value z xs‖
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    linarith

theorem value_range (z : ℂ) (f : ℕ → ℤ) (t : ℕ) :
    value z ((List.range t).map f) = ∑ k ∈ Finset.range t, (f k : ℂ) * z^k := by
  induction t with
  | zero => simp [value]
  | succ k ih =>
    rw [List.range_succ, List.map_append, value_append, Finset.sum_range_succ, ih]
    simp [value, mul_comm]
end Coeffs
end PiPrefix
