import Pair
namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section
variable {s m L a r w : ℝ}

lemma far_pair {n k l : ℕ} (h : Sharp s (width n) L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hw : |L^2-s*width n-w| ≤ (width n)⁻¹)
    (hma : width n ≤ 10^9*a^12)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r)
      - center s w a r| ≤ allowance s (width n) a := by
  have hm := width_pos n
  have hw' : 0 < sharpWeight a := exp_pos _
  have ha' : 0 < a := by linarith
  have h₁ := sharp_pair_estimate rfl h ha hr hk hl
  have h₂ := (parameters h.sl h.sr ha hr h.near hw (inv_pos.mpr hm).le
    (by rw [inv_eq_one_div,div_le_iff₀ hm]; linarith [h.mmin])
    (e := 0) (by rw [abs_zero]; positivity) (i := 0) (j := 0) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by unfold normalizeAt; positivity : 0 < normalizeAt s (width n)),
    center,abs_mul,abs_of_pos (by positivity : 0 < exp (-(a^2*s))/exp (-s))]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by unfold normalizeAt; positivity))
    (mul_le_mul (div_le_div_of_nonneg_right h.weight (exp_pos (-s)).le) h₂ (abs_nonneg _)
      (by positivity))).trans ?_
  unfold normalizeAt radius allowance
  field_simp
  have he : (6000*(10*a^2)^6 + 10^37*a^64) * width n ≤ 10^47*a^76 := by
    refine (mul_le_mul_of_nonneg_left hma (by positivity : (0:ℝ) ≤ 6000*(10*a^2)^6 + 10^37*a^64)).trans ?_
    linarith only [pow_le_pow_right₀ ha (by decide : 24 ≤ 76), show 0 ≤ a^76 by positivity]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 10^6*a^12)
  linarith only [he]

lemma pair_est {n k l : ℕ} (h : Sharp s (width n) L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hw : |L^2-s*width n-w| ≤ (width n)⁻¹)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r)
      - center s w a r| ≤ allowance s (width n) a := by
  rcases le_total (width n) (10^9*a^12) with hma|hma
  · exact far_pair h ha hr hw hma hk hl
  have h₁ := sample_bound h ha hr hw hma (e := -(3*a^2)^4/20-1) (by
    rw [abs_le]
    constructor <;> linarith only [one_le_pow₀ (n := 8) ha])
  have h₂ := sample_bound h ha hr hw hma (e := (3*a^2)^2) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [pow_le_pow_right₀ ha (by decide : 4 ≤ 8), one_le_pow₀ (n := 8) ha])
  rw [← hk, ← hl,abs_le] at h₁ h₂
  have hu : 36*(3*a^2) ≤ width n := by
    linarith only [hma,pow_le_pow_right₀ ha (by decide : 2 ≤ 12),sq_nonneg a]
  have hs := real_pair_sandwich h rfl ha hu hr hr' hk hl
  have hp : 0 ≤ normalizeAt s (width n) := by unfold normalizeAt; positivity
  rw [abs_le]
  rcases hs with H|H <;> constructor <;>
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left H.1 hp,mul_le_mul_of_nonneg_left H.2 hp]

def refBlock (s w : ℝ) (j : ℕ) :=
  ∑ u ∈ Finset.range (j+1), ∑ v ∈ Finset.range (j+1), center s w (j+1) (↑(u-v+(v-u)) : ℝ)

open Finset

lemma block_est {n h : ℕ} (hf : Sharp s (width n) (h+2))
    (hw : |((h:ℝ)+2)^2-s*width n-w| ≤ (width n)⁻¹) (j : ℕ) :
    |measured s n h j - refBlock s w j| ≤ ((j:ℝ)+1)^2 * allowance s (width n) (j+1) := by
  rw [measured_eq,refBlock,← sum_sub_distrib]
  let t := allowance s (width n) (j+1)
  rw [show ((j:ℝ)+1)^2 * allowance s (width n) (j+1) =
    ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), t by simp [t]; ring]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  let r := u-v+(v-u)
  have hr : r ≤ j := by
    have := mem_range.mp hu
    have := mem_range.mp hv
    unfold r
    omega
  have ht : |(r:ℝ)| ≤ j+1 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show r ≤ j+1 by omega)
  have hr' : 2 ≤ (j:ℝ)+1 ∨ (r:ℝ) = 0 := by
    exact_mod_cast (show 2 ≤ j+1 ∨ r = 0 by omega)
  unfold piece
  apply pair_est hf (by simp) ht hr' hw
  · simp [r]
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by change r ≤ _; omega)]
    simp [r]

lemma poly_exp (a : ℝ) :
    a^78 * exp (-(2*a^2)) ≤ 10^35 := by
  have h := pow_div_factorial_le_exp (2*a^2) (by positivity) 39
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  norm_num [Nat.factorial] at h
  linarith only [h,exp_pos (2*a^2)]

lemma gaussian (j : ℕ) :
    sharpWeight (j+1) ≤ exp (-(2*((j:ℝ)+1)^2)) * (1/2)^j := by
  have hh : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hh j) (exp_pos _).le)
  rw [sharpWeight,← exp_nat_mul, ← exp_add,exp_le_exp]
  nlinarith

lemma summand (hs : s ≤ 3) (hm : 0 < m) (j : ℕ) :
    ((j:ℝ)+1)^2 * allowance s m (j+1) ≤ (10^84/m)*(1/2)^j := by
  let a := (j:ℝ)+1
  have hu : exp s ≤ 100 := by
    have he := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3
    rw [← exp_nat_mul] at he
    norm_num at he
    exact (exp_le_exp.mpr hs).trans (by linarith)
  calc
    _ = (10^47/m) * (a^78 * sharpWeight a) * exp s := by
      unfold allowance a
      rw [exp_neg]
      field_simp
    _ ≤ (10^47/m) * ((a^78 * exp (-(2*a^2))) * (1/2)^j) * 100 := by
      rw [mul_assoc (a^78)]
      have := gaussian j
      unfold sharpWeight a at *
      gcongr
    _ ≤ (10^47/m) * (10^35 * (1/2)^j) * 100 := by
      have := poly_exp a
      gcongr
    _ = _ := by ring
