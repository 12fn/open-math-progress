import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
At equal area, compare two rectangles by sliding the starting
index of the product. One side of each rectangle may be real.
-/
noncomputable section
namespace LCTR
open Finset Filter Topology

def term (j : ℕ) (x : ℝ) : ℝ := 1 + x / (j + 1 : ℝ)

def rect (h : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range h, term (k + j) x

theorem rect_pos (h : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 < rect h x k := by
  apply prod_pos
  intro j _
  unfold term
  positivity

theorem rect_succ (h : ℕ) (x : ℝ) (k : ℕ) :
    rect (h+1) x k = rect h x k * term (k+h) x := prod_range_succ _ _

theorem slide (h : ℕ) (x : ℝ) (k : ℕ) :
    rect h x k * term (k+h) x = rect h x (k+1) * term k x := by
  rw [← rect_succ, rect, prod_range_succ', Nat.add_zero]
  simp only [rect, Nat.add_right_comm k 1, Nat.add_assoc]

def factor (h : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  1 + (h * x) / ((k+1 : ℝ) * (k+1+h+x : ℝ))

theorem step (h : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    rect h x k = factor h x k * rect h x (k+1) := by
  have eq : factor h x k * term (k+h) x = term k x := by
    unfold term factor
    push_cast
    rw [show (k:ℝ)+h+1 = k+1+h by ring]
    have hp : 0 < (k:ℝ)+1+h+x := by positivity
    field_simp
    ring
  have hp : 0 < term (k+h) x := by unfold term; positivity
  apply mul_right_cancel₀ hp.ne'
  rw [slide, mul_right_comm (factor _ _ _), eq, mul_comm]

theorem rect_limit (h : ℕ) (x : ℝ) :
    Tendsto (rect h x) atTop (𝓝 1) := by
  have ht (j : ℕ) : Tendsto (fun k : ℕ => term (k+j) x) atTop (𝓝 1) := by
    have hd : Tendsto (fun k : ℕ => ((k+j:ℕ):ℝ) + 1) atTop atTop := by
      simp only [Nat.cast_add]
      exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
    simpa only [add_zero, term] using
      (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := x)).div_atTop hd)
  simpa only [prod_const_one, rect] using!
    (tendsto_finsetProd (f := fun j k => term (k+j) x) (a := fun _ => (1:ℝ))
      (range h) (fun j _ => ht j))

theorem factor_lt {h n : ℕ} {x : ℝ} (hn : 0 < n) (_hx : 0 ≤ x)
    (area : (h:ℝ) * x = (n:ℝ)^2) (hne : h ≠ n) (k : ℕ) :
    factor h x k < factor n n k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (n:ℝ) + n < h + x := by
    have hne' : (h:ℝ) ≠ n := by exact_mod_cast hne
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) h)
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne')]
  unfold factor
  rw [area, ← sq (n:ℝ)]
  exact add_lt_add_right (div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_left (by linarith) (by positivity))) _

theorem rect_lt {h n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (area : (h:ℝ) * x = (n:ℝ)^2) (hne : h ≠ n) :
    rect h x 0 < rect n n 0 := by
  let q (k : ℕ) := rect h x k / rect n n k
  have hq (k : ℕ) : q k < q (k+1) := by
    apply (div_lt_div_iff₀ (rect_pos n (by positivity) k)
      (rect_pos n (by positivity) (k+1))).mpr
    rw [step h hx k, step n (Nat.cast_nonneg n) k]
    have hp := mul_lt_mul_of_pos_right (factor_lt hn hx area hne k)
      (mul_pos (rect_pos h hx (k+1)) (rect_pos n (x := n) (by positivity) (k+1)))
    linarith only [hp]
  have hl : Tendsto q atTop (𝓝 1) := by
    simpa only [one_div, inv_one, div_one, q] using!
      (rect_limit h x).div (rect_limit n n) one_ne_zero
  have hm : Monotone q := monotone_nat_of_le_succ fun k => (hq k).le
  exact (div_lt_one (rect_pos n (by positivity) 0)).mp
    ((hq 0).trans_le (hm.ge_of_tendsto hl 1))

end LCTR
