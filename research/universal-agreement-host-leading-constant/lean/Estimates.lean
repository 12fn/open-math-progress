import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two incidence budgets of §5.2 expressed in logarithms base K.
B = log_K b, L = log_K 8, c = log_K C and δ = B/η.
The variables i, j, d and n are real casts of the integer parameters. -/
namespace Estimates

theorem ordinary {a η B L c δ i j n d u v Z P Q : ℝ}
    (hp : 0 < η) (hs : η ≤ 1/100) (ap : 0 < a) (asq : 100*a ≤ η*η)
    (dp : 0 ≤ δ) (db : η*δ = B) (ds : 256*δ ≤ a) (size : d*B ≤ 5/4)
    (lp : 0 ≤ L) (ls : 32*L ≤ a) (cc : c ≤ a/4)
    (np : 0 ≤ n) (nd : n+1 ≤ d) (depth : n ≤ 2*η*d) (ij : i = j+n)
    (ip : 0 ≤ i) (bud : u ≤ a*(d-i)) (drop : v ≤ u+L*n)
    (z : Z = (j-2)*B-(v+L+3)*δ) (p : P = i*B-u*δ-Z) (q : Q = 1-Z) :
    P ≤ 3*η ∧ P ≤ a*(n+1)/8 ∧ Q ≤ 1+η-j*B ∧
      L+η+c+P+Q < 1+10*η-j*B ∧ L+c+P < min 3 (a*(n+1)/2) := by
  have ae : a ≤ η := by nlinarith
  have bp : 0 ≤ B := db ▸ mul_nonneg hp.le dp
  have bd : B ≤ δ := by nlinarith
  have np1 : 0 ≤ n+1 := by linarith
  have nB : n*B ≤ 5*η/2 := by
    linarith [mul_le_mul_of_nonneg_right depth bp, mul_le_mul_of_nonneg_left size hp.le]
  have big : a*(d*δ) ≤ η/50 := by
    apply le_of_mul_le_mul_left _ hp
    have b1 := mul_le_mul_of_nonneg_left size ap.le
    have b2 := congrArg (fun x => a*d*x) db
    linarith
  have pp : 0 ≤ d*δ := mul_nonneg (np1.trans nd) dp
  have sl : L*(n+1)*δ ≤ a*(d*δ) := by
    have b1 := mul_le_mul_of_nonneg_right nd dp
    have b2 := mul_le_mul_of_nonneg_left b1 lp
    have b3 := mul_le_mul_of_nonneg_right (show L ≤ a by linarith) pp
    linarith
  have pu : P ≤ n*B+2*B+3*δ+L*(n+1)*δ := by
    have b1 := mul_le_mul_of_nonneg_right drop dp
    have b2 := congrArg (fun x => x*B) ij
    linarith
  have p3 : P ≤ 3*η := by linarith
  have pn : P ≤ a*(n+1)/8 := by
    have sd : L*δ ≤ δ := by nlinarith
    have h := mul_le_mul_of_nonneg_left (show B+L*δ ≤ a/8 by linarith) np
    linarith
  have qb : Q ≤ 1+η-j*B := by
    have u1 := mul_le_mul_of_nonneg_right (show u ≤ a*d by nlinarith) dp
    have v1 := mul_le_mul_of_nonneg_right drop dp
    linarith
  refine ⟨p3,pn,qb,by linarith,lt_min (by linarith) ?_⟩
  linarith [mul_nonneg ap.le np]

/-- At a wide level both logarithmic chain caps may be replaced by 1. -/
theorem wide {a η L c n : ℝ} (ap : 0 < a) (hs : η ≤ 1/100)
    (ae : a ≤ η) (ls : 32*L ≤ a) (cc : c ≤ a/4) (deep : 6 ≤ a*n) :
    L+η+c+1+1 < 4 ∧ L+c+1 < 3 ∧ 3 ≤ a*(n+1)/2 := by
  constructor
  · linarith
  constructor
  · linarith
  · linarith

#print axioms Estimates.ordinary
#print axioms Estimates.wide
end Estimates
