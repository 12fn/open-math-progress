import Asplit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def BigIndex (n : ℕ) :=
  2 ≤ n ∧ coeff * 8 * 2^5 * (2*Real.exp 5) ≤ (n:ℝ)

lemma big_top : ∀ᶠ n : ℕ in atTop, BigIndex n :=
  (eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))

lemma BigIndex.saves {n : ℕ} (hn : BigIndex n) {R : ℕ}
    (hR : 8 ≤ R) (hcut : R ≤ cutoff n) :
    coeff * 8 * Real.log R ^ 5 * (2*Real.exp 5 / (n:ℝ)^10) ≤ 1 := by
  have h1 := hn.1
  have hc : 0 < coeff := by unfold coeff; positivity
  have hl : Real.log R ≤ (2:ℝ)*n := by
    have hh := Real.log_le_log (by positivity : 0 < (R:ℝ))
      (by exact_mod_cast hcut.trans (cutoff_bar n) : (R:ℝ) ≤ (2:ℝ)^(2*n))
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  have ht := log_nat_nonneg R
  rw [← mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ coeff*8*(2*(n:ℝ))^5*(2*Real.exp 5) := by gcongr
    _ = coeff * 8 * 2^5 * (2*Real.exp 5) * (n:ℝ)^5 := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^5 := mul_le_mul_of_nonneg_right hn.2 (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide)

lemma half_count :
    ∀ᶠ R : ℕ in atTop, ∀ n, BigIndex n → R ≤ cutoff n → ∀ F, Limited n F → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*8*Real.log (sizeR R)*((rejects R Y ∪ splitCover n F R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,rejects_light 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 8]
    with R hr hrej he hl hR8 n hn hcut F hf Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < boost R := by exact_mod_cast ((level_ge R).trans hr.hV)
  have hV := Real.log_pos hv
  have hm := sharp_numerical (by positivity : 0 < 2020*Real.exp 24)
    (by norm_num : (0:ℝ) < 4000000) (sharpW_pos R).le hlog hV
    (Nat.cast_nonneg Y) (by norm_num : (0:ℝ) ≤ 8) (log_nat_nonneg R) (by have := hn.1; positivity : 0 ≤ 2*Real.exp 5 / (n:ℝ)^10)
    (sharpW_upper (by omega) hr.hl) hr.log_ratio (hn.saves hR8 hcut)
  have herr : 4*8*Real.log (sizeR R)*((Y:ℝ)/(boost R:ℝ)^10) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ boost R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega).trans hr.hV
    have hh : (8:ℝ)*(16*Real.log (sizeR R)) ≤ (boost R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 3 ≤ 10))
      rw [pow_succ']
      exact mul_le_mul (le_trans (by exact_mod_cast hR8 : (8:ℝ) ≤ R) hrv) (he.trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hr.hV) _)) (by positivity) (by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hmain := splitCover_bound hr hl hY hy hn.1 hf
  have hs' : 16*8*Real.log (sizeR R)*((rejects R Y).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (8:ℝ) ≤ (R:ℝ)^2 := by nlinarith [show (8:ℝ) ≤ R by exact_mod_cast hR8]
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (rejects R Y) (splitCover n F R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*8*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hmain h0,Nat.cast_nonneg (α:=ℝ) Y]


#print axioms half_count
