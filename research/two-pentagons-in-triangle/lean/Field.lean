import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-! Verified evaluation of integer cubics at the distinguished real root. -/
namespace Pent
noncomputable section

def f (q : ℝ) := q^4 + q^3 - 4*q^2 - 4*q + 1
def bot : ℝ := 1956295201467611275857133495739 / 10^30
def top : ℝ := 1956295201467611275857133495740 / 10^30

structure Root (q : ℝ) : Prop where
  zero : f q = 0
  lo : bot ≤ q
  hi : q ≤ top

theorem exists_root : ∃ q, Root q := by
  have h : bot ≤ top := by norm_num [bot,top]
  obtain ⟨q, ⟨hl,hu⟩, hq⟩ := intermediate_value_Icc h (show Continuous f by
    unfold f; fun_prop).continuousOn (show (0:ℝ) ∈ Set.Icc (f bot) (f top) by
      constructor <;> norm_num [bot,top,f])
  exact ⟨q,hq,hl,hu⟩

structure P where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def num (z : ℤ) : P := ⟨z,0,0,0⟩
instance : Add P := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩
instance : Sub P := ⟨fun x y => ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩⟩
def shift (x : P) : P := ⟨-x.d,x.a+4*x.d,x.b+4*x.d,x.c-x.d⟩
def times (k : ℤ) (x : P) : P := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
instance : Mul P := ⟨fun x y =>
  times x.a y + shift (times x.b y + shift (times x.c y + shift (times x.d y)))⟩

def ev (q : ℝ) (x : P) : ℝ := x.a + x.b*q + x.c*q^2 + x.d*q^3
variable {q : ℝ}
@[simp] theorem ev_num (q : ℝ) (n : ℤ) : ev q (num n) = n := by simp [ev,num]
@[simp] theorem ev_add (q : ℝ) (x y : P) : ev q (x+y) = ev q x + ev q y := by
  change ev q ⟨_,_,_,_⟩ = _
  simp [ev]; ring
@[simp] theorem ev_sub (q : ℝ) (x y : P) : ev q (x-y) = ev q x - ev q y := by
  change ev q ⟨_,_,_,_⟩ = _
  simp [ev]; ring
@[simp] theorem ev_times (q : ℝ) (n : ℤ) (x : P) : ev q (times n x) = n * ev q x := by
  simp [ev,times]; ring
theorem Root.ev_shift (h : Root q) (x : P) : ev q (shift x) = q * ev q x := by
  have e := h.zero
  unfold f at e
  simp [ev,shift]
  linear_combination -(x.d:ℝ)*e
theorem Root.ev_mul (h : Root q) (x y : P) : ev q (x*y) = ev q x * ev q y := by
  change ev q (times x.a y + shift (times x.b y + shift (times x.c y + shift (times x.d y)))) = _
  simp [h.ev_shift]
  unfold ev; ring

def scale : ℤ := 10^24
def lo1 : ℤ := 1956295201467611275857133
def lo2 : ℤ := 3827090915285201791004255
def lo3 : ℤ := 7486919593152728675775987
def low (x n : ℤ) : ℤ := x * (if 0 ≤ x then n else n+1)
def lower (v : P) : ℤ :=
  v.a*scale + low v.b lo1 + low v.c lo2 + low v.d lo3
def ok (v : P) : Bool := decide (0 ≤ lower v)

theorem low_le (x n : ℤ) (t : ℝ) (l : (n:ℝ) ≤ t) (u : t ≤ (n:ℝ)+1) :
    (low x n:ℝ) ≤ x*t := by
  unfold low
  split
  · push_cast; exact mul_le_mul_of_nonneg_left l (by exact_mod_cast ‹0 ≤ x›)
  · push_cast; exact mul_le_mul_of_nonpos_left u (by exact_mod_cast (show x ≤ 0 by omega))

theorem Root.sound (h : Root q) (v : P) (hv : ok v = true) : 0 ≤ ev q v := by
  have l := h.lo
  have u := h.hi
  have pos : 0 ≤ bot := by norm_num [bot]
  have h2 := pow_le_pow_left₀ pos l 2
  have h3 := pow_le_pow_left₀ pos l 3
  have k2 := pow_le_pow_left₀ (pos.trans l) u 2
  have k3 := pow_le_pow_left₀ (pos.trans l) u 3
  have a1 := low_le v.b lo1 (q*scale) (by norm_num [scale,lo1,bot] at *; linarith)
    (by norm_num [scale,lo1,top] at *; linarith)
  have a2 := low_le v.c lo2 (q^2*scale) (by norm_num [scale,lo2,bot] at *; linarith)
    (by norm_num [scale,lo2,top] at *; linarith)
  have a3 := low_le v.d lo3 (q^3*scale) (by norm_num [scale,lo3,bot] at *; linarith)
    (by norm_num [scale,lo3,top] at *; linarith)
  have z : 0 ≤ lower v := of_decide_eq_true hv
  have z' : (0:ℝ) ≤ lower v := by exact_mod_cast z
  unfold lower at z'
  push_cast at z'
  unfold ev
  norm_num [scale] at a1 a2 a3 z'
  linarith only [a1,a2,a3,z']

end
end Pent
