import Exponent
import Mathlib.Tactic.LinearCombination

/-!
Root at a leaf. A limb includes the edge from its parent. The four
constructors have zero to three children, hence degrees one to four.
-/
noncomputable section
open Real
namespace Randic
inductive Limb where
  | tip
  | line (a : Limb)
  | fork (a b : Limb)
  | fan (a b c : Limb)

open Limb

def edges : Limb → ℕ
  | tip => 1
  | line a => edges a + 1
  | fork a b => edges a + edges b + 1
  | fan a b c => edges a + edges b + edges c + 1

def branched : Limb → Prop
  | tip => False
  | line a => branched a
  | fork _ _ => True
  | fan _ _ _ => True

/-- Actual Randić sum, given the parent's degree d. -/
def index (x : ℝ) : Limb → ℝ → ℝ
  | tip, d => (d * 1)^x
  | line a, d => (d * 2)^x + index x a 2
  | fork a b, d => (d * 3)^x + index x a 3 + index x b 3
  | fan a b c, d => (d * 4)^x + index x a 4 + index x b 4 + index x c 4

/-- Sum of normalized weights minus one per edge. Parent's weight p. -/
def gain (t : ℝ) : Limb → ℝ → ℝ
  | tip, p => p * U t - 1
  | line a, p => p - 1 + gain t a 1
  | fork a b, p => p * W t - 1 + gain t a (W t) + gain t b (W t)
  | fan a b c, p => p * V t - 1 + gain t a (V t) + gain t b (V t) + gain t c (V t)

def X (t : ℝ) (a : Limb) (p : ℝ) := gain t a p - (p - 1) - (U t - 1)

lemma normalizeEdge {d e : ℝ} (hd : 0 < d) (he : 0 < e) (t : ℝ) :
    (4:ℝ)^t * (d*e)^(-t) = (2/d)^t * (2/e)^t := by
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    ← Real.div_rpow (by norm_num) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

lemma normalize (t : ℝ) (a : Limb) (d : ℝ) (hd : 0 < d) :
    (4:ℝ)^t * index (-t) a d = gain t a ((2/d)^t) + edges a := by
  induction a generalizing d with
  | tip => simp only [index, gain, edges, U, normalizeEdge hd (show (0:ℝ)<1 by norm_num)]; norm_num
  | line a ih =>
    rw [index, mul_add, normalizeEdge hd (show (0:ℝ)<2 by norm_num), ih 2 (by norm_num)]
    norm_num [edges,gain]; ring
  | fork a b ia ib =>
    simp only [index, mul_add, normalizeEdge hd (show (0:ℝ)<3 by norm_num),
      ia 3 (by norm_num), ib 3 (by norm_num), gain, edges, W, Nat.cast_add, Nat.cast_one]
    ring
  | fan a b c ia ib ic =>
    simp only [index, mul_add, normalizeEdge hd (show (0:ℝ)<4 by norm_num),
      ia 4 (by norm_num), ib 4 (by norm_num), ic 4 (by norm_num), gain, edges, V,
      Nat.cast_add, Nat.cast_one]
    rw [show (2:ℝ)/4 = 1/2 by norm_num]
    ring

def pathValue (x : ℝ) (n : ℕ) := 2 * (2:ℝ)^x + ((n:ℝ)-3) * (4:ℝ)^x

lemma excess (t : ℝ) (a : Limb) :
    (4:ℝ)^t * (index (-t) a 1 - pathValue (-t) (edges a + 1)) = X t a (U t) := by
  have e2 : (4:ℝ)^t * (2:ℝ)^(-t) = U t := by
    simpa [U] using normalizeEdge (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num) t
  have e4 : (4:ℝ)^t * (4:ℝ)^(-t) = 1 := by
    rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
  rw [mul_sub, normalize t a 1 (by norm_num), div_one, pathValue, X]
  push_cast
  unfold U at *
  linear_combination -2 * e2 - ((edges a:ℝ)-2) * e4

lemma X_tip (t p : ℝ) : X t tip p = (p-1)*(U t-1) := by unfold X; rw [gain]; ring
lemma X_line (t p : ℝ) (a : Limb) : X t (line a) p = X t a 1 := by unfold X; rw [gain]; ring
lemma X_fork (t p : ℝ) (a b : Limb) : X t (fork a b) p =
    A t - (p - V t)*(1-W t) + X t a (W t) + X t b (W t) := by
  unfold X; rw [gain, A_eq]; ring
lemma X_fan (t p : ℝ) (a b c : Limb) : X t (fan a b c) p =
    B t - (p - V t)*(1-V t) + X t a (V t) + X t b (V t) + X t c (V t) := by
  unfold X; rw [gain, B_eq]; ring

end Randic
