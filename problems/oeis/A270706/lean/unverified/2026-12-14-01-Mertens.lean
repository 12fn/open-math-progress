import Mangoldt
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

lemma U_bds (x : ℕ) : |U x| ≤ 10 := by
  have h := partial_bds x
  unfold partialSum at h
  have hg := mul_le_mul_of_nonneg_right (charSum_bds x).2 (w_bds x).1
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (show |U x-(charSum x:ℝ)*w x| ≤ 8-2*w x by linarith)),
    mul_nonneg (charSum_bds x).1 (w_bds x).1, w_bds x]

lemma twist_id (x : ℕ) :
    U x = ∑ d ∈ Icc 1 x, (chi d:ℝ)*Λ d/d * mainWeight 1 (x/d) := by
  let f (d k : ℕ) := ((chi d:ℝ)*Λ d/d) * ((chi k:ℝ)/k)
  have he : denoms 1 = fun n => Icc 1 n := by ext; simp [denoms]
  simp only [mainWeight,he,mul_sum]
  rw [←convolution x f]
  refine sum_congr rfl fun j hj => ?_
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  dsimp only [w]
  rw [←vonMangoldt_sum,sum_div,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hv : d*(j/d) = j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hc : (chi j:ℝ) = (chi d:ℝ)*chi (j/d) := by
    rw [←Int.cast_mul,←chi_mul,hv]
  unfold f
  rw [hc,div_mul_div_comm,←Nat.cast_mul,hv]
  ring

lemma twist_cost {d x : ℕ} (hd : 0 < d) (hx : d ≤ x) :
    |(chi d:ℝ)*Λ d/d * (mainWeight 1 x-mainWeight 1 (x/d))| * x ≤ 4 * Λ d := by
  have hh := Nat.div_pos hx hd
  have h1 : (x:ℝ) ≤ 2*↑(x/d:ℕ)*d := by
    apply (floor_bounds hd).2.trans
    have : (1:ℝ) ≤ ↑(x/d:ℕ) := by exact_mod_cast hh
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hw := Smooth.weight_near hh (Nat.div_le_self x d)
  have hl : 0 ≤ Λ d := by simp
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg hl,Nat.abs_cast]
  apply (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hl (chi_abs d)) (by positivity)) hw (abs_nonneg _) (by positivity))
    h1 (by positivity) (by positivity)).trans
  field_simp
  exact le_of_eq (by ring)

lemma twist_small {x : ℕ} (hx : 0 < x) : |twist x| ≤ 76 := by
  have hh : |twist x*mainWeight 1 x-U x| ≤ 28 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (x:ℝ))
    rw [twist,twist_id,sum_mul,←sum_sub_distrib]
    simp_rw [←mul_sub]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity : 0 ≤ (x:ℝ))).trans
    rw [sum_mul]
    apply (sum_le_sum fun d hd => twist_cost (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans
    rw [←mul_sum]
    linarith [psi x]
  have hi := U_bds x
  have hl : |twist x*mainWeight 1 x| ≤ 38 := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (by linarith [(weight_interval hx).1] : 0 ≤ mainWeight 1 x)] at hl
  linarith [mul_le_mul_of_nonneg_left (weight_interval hx).1 (abs_nonneg (twist x))]

lemma estimate {x : ℕ} (hx : 0 < x) : |V x - log x| ≤ 83 := by
  have h : V x = mang x - twist x := by
    rw [V,mang,twist,←sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [h,abs_le]
  constructor <;> linarith [abs_le.mp (twist_small hx),abs_le.mp (mang_diff hx)]


def W (B : ℕ) := V B + 84

lemma W_bds {x : ℕ} (hx : 0 < x) : 1+log x ≤ W x ∧ W x ≤ log x + 167 := by
  unfold W
  constructor <;> linarith [abs_le.mp (estimate hx)]

lemma W_pos (x : ℕ) : 1 ≤ W x := by
  by_cases hx : x = 0
  · simp [hx,W,V]
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  exact (le_add_of_nonneg_right (Real.log_nonneg h1)).trans (W_bds (by omega : 0 < x)).1

lemma W_step (p : ℕ) : W (p+1) = W p + (1-(chi (p+1):ℝ)) * Λ (p+1) / (↑(p+1:ℕ):ℝ) := by
  rw [W,W,V,V,sum_Icc_succ_top (by omega)]
  ring

lemma W_mono : Monotone W := by
  apply monotone_nat_of_le_succ
  intro p
  rw [W_step]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr
    ((le_abs_self _).trans (chi_abs _))) (by simp)) (by positivity))

lemma jump {p : ℕ} (hp : Inert (p+1)) :
    W (p+1) = W p + 2 * log (↑(p+1:ℕ):ℝ) / (↑(p+1:ℕ):ℝ) := by
  have hχ : chi (p+1) = -1 := by
    obtain ⟨_,h⟩ := hp
    unfold chi;split_ifs <;> omega
  rw [W_step,vonMangoldt_apply_prime hp.1,hχ]
  push_cast
  ring

end
end A270706.Sift
