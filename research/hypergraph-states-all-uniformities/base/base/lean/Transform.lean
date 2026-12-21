import Pair
import Signs

noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 1200000

/-- Product overlap with t ones already selected. Inputs are bra coordinates in the X basis. -/
def amp : List (ℂ × ℂ) → ℕ → ℂ
 | [], t => sign t
 | p::l, t => (p.1+p.2)/2 * amp l t + (p.1-p.2)/2 * amp l (t+1)

def T (j : ℝ) (a b : ℕ) := w j * cos (ang j)^a * sin (ang j)^b
def W (j : ℝ) (t a b : ℕ) :=
  T j a b * sin ((2*t+a+b:ℝ) * ang j - b*π/2)
def C (t : ℕ) : Table ℝ := fun a b =>
  ((0:ℝ)^b + 0^a*(-1)^t)/2 + W 1 t a b + W 3 t a b + W 5 t a b + W 7 t a b
def Z (t : ℕ) : Table ℂ := fun a b => C t a b

private lemma Wshift (j : ℝ) (t a b : ℕ) :
    W j t (a+1) b = (W j t a b + W j (t+1) a b)/2 ∧
    W j t a (b+1) = (W j t a b - W j (t+1) a b)/2 := by
  let x := (2*t+a+b:ℝ)*ang j - b*π/2
  let y := x + ang j
  simp only [W,T,Nat.cast_add,Nat.cast_one,pow_succ]
  rw [show (2*t+(a+1)+b:ℝ)*ang j - b*π/2 = y by unfold y x; ring,
      show (2*t+a+(b+1):ℝ)*ang j - (b+1)*π/2 = y-π/2 by unfold y x; ring,
      show (2*(t+1)+a+b:ℝ)*ang j - b*π/2 = y+ang j by unfold y x; ring,
      show (2*t+a+b:ℝ)*ang j - b*π/2 = y-ang j by unfold y x; ring,
      sin_sub_pi_div_two, sin_sub y (ang j), sin_add y (ang j)]
  constructor <;> ring

private lemma shift (t a b : ℕ) :
    C t (a+1) b = (C t a b + C (t+1) a b)/2 ∧
    C t a (b+1) = (C t a b - C (t+1) a b)/2 := by
  simp only [C, (Wshift _ t a b).1, (Wshift _ t a b).2, pow_succ]
  constructor <;> ring

private lemma combine (r s : ℂ) (A B : Table ℂ) (l : List (ℂ × ℂ)) :
    ev (fun a b => r*A a b + s*B a b) l = r*ev A l + s*ev B l := by
  induction l generalizing A B with
  | nil => rfl
  | cons p l ih =>
    simp only [ev]
    rw [← ih]
    congr 1
    funext a b
    simp only [step]
    ring

theorem transform (l : List (ℂ × ℂ)) (t : ℕ) : amp l t = ev (Z t) l := by
  induction l generalizing t with
  | nil =>
    simp only [amp,ev,Z]
    congr 1
    rw [signs]
    simp only [C, W, T, wave, Nat.cast_zero, pow_zero, mul_one, one_mul, add_zero, zero_mul,
      zero_div, sub_zero]
    ring_nf
  | cons p l ih =>
    rw [amp,ih,ih, ← combine,ev]
    congr 1
    funext a b
    simp only [step,Z,(shift t a b).1,(shift t a b).2]
    push_cast
    ring

private lemma phase (m L b : ℕ) (j : ℝ) (hj : j = 2*m+1) :
    sin ((16*(L:ℝ)+8)*ang j - b*π/2) =
      (-1:ℝ)^L * (-1:ℝ)^m * cos (b*π/2) := by
  have h : (16*(L:ℝ)+8)*ang j - b*π/2 =
      π/2 - b*π/2 + (m:ℝ)*π + (L:ℝ)*π + ((L*m:ℕ):ℝ)*(2*π) := by
    unfold ang; rw [hj]; push_cast; ring
  rw [h,sin_add_nat_mul_two_pi,sin_add_nat_mul_pi,sin_add_nat_mul_pi,sin_pi_div_two_sub]
  ring

def alt (a b : ℕ) := T 1 a b - T 3 a b + T 5 a b - T 7 a b

theorem spectrum (L a b : ℕ) (h : a+b=16*L+8) :
    C 0 a b = ((0:ℝ)^b+0^a)/2 + (-1:ℝ)^L * cos (b*π/2) * alt a b := by
  have e : (a:ℝ)+b=16*L+8 := by exact_mod_cast h
  simp only [C, W, alt, Nat.cast_zero, zero_add, mul_zero, pow_zero, mul_one,e,
      phase 0 L b 1 (by norm_num), phase 1 L b 3 (by norm_num),
      phase 2 L b 5 (by norm_num), phase 3 L b 7 (by norm_num)]
  ring

theorem endpoint (A : Table ℂ) (m : ℕ) :
    ev A (List.replicate m (1,0)) = A m 0 ∧ ev A (List.replicate m (0,1)) = A 0 m := by
  induction m generalizing A with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [List.replicate_succ,List.replicate_succ,ev,ev,
        (ih (step (1,0) A)).1,(ih (step (0,1) A)).2]
    simp [step]
end Nine
