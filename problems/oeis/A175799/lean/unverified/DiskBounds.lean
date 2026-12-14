import Problem
import Lists

namespace PiPrefix
open OMA.S_oeis_a175799 Polynomial

def weight (c e k : ℕ) := c + e*k

def tailMass (r : ℚ) (c e t : ℕ) : ℚ :=
  9 * r^t * (weight c e t / (1-r) + e*r/(1-r)^2)

theorem tailMass_nonneg {r : ℚ} (hr : 0 ≤ r) (h1 : r < 1) (c e t : ℕ) :
    0 ≤ tailMass r c e t := by unfold tailMass; positivity

theorem tailMass_step {r : ℚ} (h1 : r < 1) (c e k : ℕ) :
    tailMass r c e k = 9*(weight c e k)*r^k + tailMass r c e (k+1) := by
  unfold tailMass weight
  push_cast
  rw [pow_succ]
  field_simp [ne_of_gt (sub_pos.mpr h1)]
  <;> ring

noncomputable def prefixSum (c e t : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range t, ((weight c e k * d k : ℕ) : ℂ) * z^k

theorem prefixSum_zero_weight (n : ℕ) (z : ℂ) :
    prefixSum 1 0 (n+1) z = ((P n).map (algebraMap ℚ ℂ)).eval z := by
  simp [prefixSum, weight, P, Polynomial.map_sum, eval_finsetSum]

theorem prefixSum_linear_weight (n : ℕ) (z : ℂ) :
    prefixSum 0 1 (n+1) z = z * ((P n).map (algebraMap ℚ ℂ)).derivative.eval z := by
  simp only [prefixSum, P, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_pow, eval_X,
    eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases k <;> simp [weight, pow_succ] <;> ring

theorem prefix_tail_bound {r : ℚ} (hr : 0 ≤ r) (h1 : r < 1) (c e t u : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ (r : ℝ)) :
    ‖prefixSum c e (t+u) z - prefixSum c e t z‖ ≤
      (tailMass r c e t : ℝ) - (tailMass r c e (t+u) : ℝ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    let k := t+u
    have hk (j : ℕ) : (d j : ℝ) ≤ 9 := by
      have : d j < 10 := Nat.mod_lt _ (by decide)
      exact_mod_cast (show d j ≤ 9 by omega)
    have hg : ‖((weight c e k * d k : ℕ) : ℂ) * z^k‖ ≤ (9*(weight c e k)*r^k : ℚ) := by
      simp only [norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_mul]
      push_cast
      have hp : ‖z‖^k ≤ (r : ℝ)^k := pow_le_pow_left₀ (norm_nonneg _) hz _
      calc
        _ ≤ (weight c e k : ℝ) * 9 * (r : ℝ)^k := by gcongr; exact hk _
        _ = _ := by ring
    have ha : prefixSum c e (t+(u+1)) z =
        prefixSum c e k z + ((weight c e k * d k : ℕ) : ℂ) * z^k := by
      simp only [prefixSum, k, ← Nat.add_assoc, Finset.sum_range_succ]
    rw [ha, add_sub_right_comm]
    have hstep := congrArg (fun x : ℚ => (x : ℝ)) (tailMass_step h1 c e k)
    simp only [Rat.cast_add] at hstep
    apply (norm_add_le ..).trans
    dsimp [k] at *
    rw [← Nat.add_assoc]
    linarith

def approxCoeff (r : ℚ) (S : ℕ) (digit : ℕ → ℕ) (c e k : ℕ) : ℤ :=
  (weight c e k : ℤ) * ⌊(S : ℚ) * digit k * r^k⌋

def approxList (r : ℚ) (S : ℕ) (digit : ℕ → ℕ) (c e t : ℕ) : List ℤ :=
  (List.range t).map (approxCoeff r S digit c e)

theorem rounding_error (r : ℚ) (S a k : ℕ) :
    |(⌊(S : ℚ)*a*r^k⌋ : ℝ) - (S : ℝ)*a*(r : ℝ)^k| ≤ 1 := by
  let x : ℚ := S*a*r^k
  have hl : ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have hu : (x : ℝ) < (⌊x⌋ : ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one x
  have hx : (x : ℝ) = (S : ℝ)*a*(r : ℝ)^k := by simp [x]
  change |(⌊x⌋ : ℝ) - _| ≤ 1
  rw [← hx, abs_le]
  constructor <;> linarith

theorem approx_error (r : ℚ) (S : ℕ) (digit : ℕ → ℕ) (c e t : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hd : ∀ k < t, digit k = d k) :
    ‖Coeffs.value w (approxList r S digit c e t) - S*prefixSum c e t ((r : ℂ)*w)‖ ≤
      (t*(weight c e t) : ℕ) := by
  rw [approxList, Coeffs.value_range, prefixSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range t, (weight c e t : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkt := Finset.mem_range.mp hk
      rw [approxCoeff, hd k hkt]
      let a : ℤ := ⌊(S : ℚ) * d k * r^k⌋
      let y : ℝ := (a : ℝ) - (S : ℝ)*(d k)*(r : ℝ)^k
      have hy : |y| ≤ 1 := rounding_error r S (d k) k
      have he : (((weight c e k : ℤ)*a : ℤ) : ℂ)*w^k -
          S * (((weight c e k * d k : ℕ) : ℂ) * ((r : ℂ)*w)^k) =
          (weight c e k : ℂ) * (y : ℂ) * w^k := by
        dsimp [y]; push_cast; ring
      rw [he, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc
        _ ≤ (weight c e k : ℝ) * 1 * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hw
        _ ≤ _ := by simp [weight]; exact_mod_cast Nat.mul_le_mul_left e hkt.le
    _ = _ := by simp

def approxBudget (r : ℚ) (S c e t : ℕ) : ℚ :=
  t * weight c e t + (S : ℚ)*tailMass r c e t

theorem norm_approx_at_zero {r : ℚ} (hr : 0 ≤ r) (h1 : r < 1) (S : ℕ) (digit : ℕ → ℕ)
    (c e t n : ℕ) (ht : t ≤ n+1) {w : ℂ} (hw : ‖w‖ ≤ 1) (hd : ∀ k < t, digit k = d k)
    (hzero : prefixSum c e (n+1) ((r : ℂ)*w) = 0) :
    ‖Coeffs.value w (approxList r S digit c e t)‖ ≤ (approxBudget r S c e t : ℝ) := by
  let z := (r : ℂ)*w
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hz : ‖z‖ ≤ (r : ℝ) := by
    dsimp [z]; rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hr']
    simpa using mul_le_mul_of_nonneg_left hw hr'
  have ht' := prefix_tail_bound hr h1 c e t (n+1-t) hz
  rw [Nat.add_sub_of_le ht, hzero, zero_sub, norm_neg] at ht'
  have ht0 : (0:ℝ) ≤ (tailMass r c e (n+1) : ℝ) := by exact_mod_cast tailMass_nonneg hr h1 c e (n+1)
  have hnorm : ‖(S : ℂ)*prefixSum c e t z‖ ≤ (S : ℝ)*(tailMass r c e t : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]; gcongr; linarith
  have he := approx_error r S digit c e t hw hd
  have htriangle := norm_add_le (Coeffs.value w (approxList r S digit c e t) - (S:ℂ)*prefixSum c e t z)
    ((S:ℂ)*prefixSum c e t z)
  rw [sub_add_cancel] at htriangle
  dsimp [approxBudget]
  push_cast
  dsimp [z] at htriangle hnorm
  push_cast at he
  linarith

end PiPrefix
