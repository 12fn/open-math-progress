import Afreecover
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def coeff := (64:ℝ) * (2020*Real.exp 24)^3 * 4000000^2
noncomputable def barrier (R : ℕ) := Real.log R + 5 * Real.log (Real.log R)
def HeavySet (S : Finset ℕ) (R : ℕ) :=
  barrier R + Real.log coeff + 5 < primeMass (· ∈ S) R

lemma HeavySet.saves {S : Finset ℕ} {R : ℕ} (hs : HeavySet S R) (hr : High R) :
    coeff * R * Real.log R ^ 5 * Real.exp (5-primeMass (· ∈ S) R) ≤ 1 := by
  have hl := hr.hl
  have hc : 0 < coeff := by unfold coeff; positivity
  have hlog : 0 < Real.log R := by linarith
  have hR := hr.hr
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_one]
  norm_num only [Nat.cast_ofNat]
  unfold HeavySet barrier at hs
  linarith

lemma sharp_numerical {D K W L V x r t e : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hw : 0 ≤ W) (hl : 0 ≤ L) (hv : 0 < V)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 ≤ t) (he : 0 ≤ e)
    (h1 : W ≤ D*t) (h2 : L ≤ K*t*V)
    (h3 : (64*D^3*K^2)*r*t^5*e ≤ 1) :
    4*r*L*(4*x*W^3*(e*L)/V^2) ≤ x/4 := by
  calc
    _ ≤ 4*r*(K*t*V)*(4*x*(D*t)^3*(e*(K*t*V))/V^2) := by gcongr
    _ = x/4*((64*D^3*K^2)*r*t^5*e) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3

lemma sharp_count :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, HeavySet S R → ∀ Y,
      sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      4*(R:ℝ)*Real.log (sizeR R)*((rejects R Y ∪ freeCover S R Y).card:ℝ) ≤ Y := by
  filter_upwards [high_top,rejects_light 16 (by norm_num),
    level_error (C := 16) (by norm_num),log_size_top.eventually (eventually_ge_atTop 1)]
    with R hr hrej he hl S hs Y hY hy
  have hR := hr.hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlog : 0 ≤ Real.log (sizeR R) := by linarith
  have hv : (1:ℝ) < boost R := by exact_mod_cast ((level_ge R).trans hr.hV)
  have hV := Real.log_pos hv
  have hm := sharp_numerical (by positivity : 0 < 2020*Real.exp 24)
    (by norm_num : (0:ℝ) < 4000000) (sharpW_pos R).le hlog hV
    (Nat.cast_nonneg Y) (Nat.cast_nonneg R) (log_nat_nonneg R) (Real.exp_pos _).le
    (sharpW_upper (by omega) hr.hl) hr.log_ratio (hs.saves hr)
  have herr : 4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(boost R:ℝ)^10) ≤ Y/4 := by
    have hrv : (R:ℝ) ≤ boost R := by
      have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
      have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
      exact_mod_cast (show R ≤ levelR R by unfold levelR; omega).trans hr.hV
    have hh : (R:ℝ)*(16*Real.log (sizeR R)) ≤ (boost R:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 3 ≤ 10))
      rw [pow_succ']
      exact mul_le_mul hrv (he.trans (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hr.hV) _)) (by positivity) (by positivity)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) Y)]
  have hmain := freeCover_bound hr hl hY hy S
  have hs' : 16*(R:ℝ)*Real.log (sizeR R)*((rejects R Y).card:ℝ) ≤ Y := by
    refine le_trans ?_ (hrej Y hY hy)
    have hh : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith
    gcongr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (rejects R Y) (freeCover S R Y))
  rw [Nat.cast_add] at hu
  have h0 : 0 ≤ 4*(R:ℝ)*Real.log (sizeR R) := by positivity
  linarith only [hm,herr,hs',mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hmain h0,Nat.cast_nonneg (α:=ℝ) Y]

#print axioms sharp_count
