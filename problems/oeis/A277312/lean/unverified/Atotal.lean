import Amulti
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def front (R : ℕ) := Real.log R + 3 * Real.log (Real.log R)
noncomputable def cost := (64:ℝ) * (2020*Real.exp 24)^3 * 4000^2
noncomputable def expCost := 265 + 256*Real.exp 128
def Costly (S : Finset ℕ) (R : ℕ) :=
  front R + Real.log cost + expCost < primeMass (· ∈ S) R

lemma Costly.saves {S : Finset ℕ} {R : ℕ} (hs : Costly S R) (hr : High R) :
    cost * R * Real.log R ^ 3 * Real.exp (expCost-primeMass (· ∈ S) R) ≤ 1 := by
  have hl := hr.hl
  have hc : 0 < cost := by unfold cost; positivity
  have hlog : 0 < Real.log R := by linarith
  have hR := hr.hr
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_one]
  norm_num only [Nat.cast_ofNat]
  unfold Costly front at hs
  linarith

lemma exp_four (i : ℕ) : (i:ℝ)^2 * Real.exp (-(4*(i:ℝ))) ≤ (1/2:ℝ)^i := by
  have h1 : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  have h2 : Real.exp 4 ≥ 8 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 8)).mp
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  rw [Real.exp_neg,mul_comm 4,Real.exp_nat_mul,← div_eq_mul_inv]
  calc
    _ ≤ ((2:ℝ)^i)^2/8^i := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm i,pow_mul,← div_pow]; norm_num

lemma half_series (R : ℕ) : (∑ i ∈ Icc 1 R, (1/2:ℝ)^i) ≤ 2 := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (hh.summable.sum_le_tsum (Icc 1 R) (fun _ _ => by positivity)).trans ?_
  rw [hh.tsum_eq]; norm_num

lemma multi_numeric {D K W L V x r t e i a : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hw : 0 ≤ W) (hl : 0 ≤ L) (hv : 0 < V) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hi : 0 ≤ i) (ha : 0 ≤ a)
    (h1 : W ≤ D*t) (h2 : L ≤ K*i*V)
    (h3 : (64*D^3*K^2)*r*t^3*e ≤ 1) :
    4*r*L*(4*x*W^3*(e*a*L)/V^2) ≤ x/4*(i^2*a) := by
  calc
    _ ≤ 4*r*(K*i*V)*(4*x*(D*t)^3*(e*a*(K*i*V))/V^2) := by gcongr
    _ = x/4*(i^2*a)*((64*D^3*K^2)*r*t^3*e) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3

lemma multi_piece {R Y : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    {S : Finset ℕ} (hs : Costly S R) (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) :
    4*(R:ℝ)*Real.log (sizeR R)*((multiCover S R Y).card:ℝ) ≤
      Y/2 + R*(4*(R:ℝ)*Real.log (sizeR R)*((Y:ℝ)/(levelR R:ℝ)^10)) := by
  have h0 : 0 ≤ Real.log (sizeR R) := by linarith
  let c := 4*(R:ℝ)*Real.log (sizeR R)
  have hc : 0 ≤ c := by unfold c; positivity
  have hpiece (i : ℕ) (hi : i ∈ Icc 1 R) :
      c*((multiCell S R Y i).card:ℝ) ≤ Y/4 * (1/2:ℝ)^i + c*((Y:ℝ)/(levelR R:ℝ)^10) := by
    refine (mul_le_mul_of_nonneg_left (multiCell_bound hr hl hY hy S hi) hc).trans ?_
    rw [mul_add]
    apply add_le_add_left
    have hv := Real.log_pos (by exact_mod_cast ((level_ge R).trans (lev_bounds hi).1) :
      (1:ℝ) < lev R i)
    have hm := multi_numeric (by positivity : 0 < 2020*Real.exp 24)
      (by norm_num : (0:ℝ) < 4000) (sharpW_pos R).le h0 hv (Nat.cast_nonneg Y)
      (Nat.cast_nonneg R) (log_nat_nonneg R) (Real.exp_pos _).le (Nat.cast_nonneg i)
      (Real.exp_pos (-(4*(i:ℝ)))).le (sharpW_upper (by have := hr.hr; omega) hr.hl)
      (log_lev hi) (hs.saves hr)
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_four i) (by positivity))
  refine (mul_le_mul_of_nonneg_left (card_biUnion_real _ _) hc).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hpiece).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply add_le_add_left
  linarith only [mul_le_mul_of_nonneg_left (half_series R) (Nat.cast_nonneg (α:=ℝ) Y)]

#print axioms multi_piece
