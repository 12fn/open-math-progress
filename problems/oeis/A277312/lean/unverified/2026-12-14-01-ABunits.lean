import AAbias
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def blockUnit (R : ℕ) :=
  Real.log (sizeR R) / ((R:ℝ)+1)^2

lemma blockUnit_nonneg (R : ℕ) : 0 ≤ blockUnit R :=
  div_nonneg (log_nat_nonneg _) (by positivity)

lemma blockUnit_grows (R : ℕ) : 4*blockUnit R ≤ blockUnit (R+1) := by
  have h1 : 16*Real.log (sizeR R) ≤ Real.log (sizeR (R+1)) := by
    rw [(log_sizes R).2,(log_sizes (R+1)).2,level_prev (Nat.succ_pos R),
      Nat.succ_sub_one,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have h : (exponentR R:ℝ) ≤ exponentR (R+1) :=
      Nat.cast_le.mpr (by unfold exponentR; omega)
    linarith only [mul_le_mul_of_nonneg_right h (log_nat_nonneg (levelR R))]
  unfold blockUnit
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 4*((R:ℝ)+1+1)^2 ≤ 16*((R:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ((R:ℝ)+1)),
    mul_le_mul_of_nonneg_left h2 (log_nat_nonneg (sizeR R))]

lemma blockUnit_sum (R : ℕ) : ∑ r ∈ range (R+1), blockUnit r ≤ 2*blockUnit R := by
  induction R with
  | zero => simp; linarith [blockUnit_nonneg 0]
  | succ R ih =>
    rw [sum_range_succ]
    linarith only [ih,blockUnit_grows R,blockUnit_nonneg R]

lemma share_cap {X : ℕ} (hx : 2 ≤ X) (h : 1 ≤ Real.log X) :
    ∑ p ∈ Nat.primesLE X, logShare p ≤ 11 * Real.log X := by
  have hl := (logShare_upper hx)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<1+Real.log X by linarith)]

lemma logShare_to_mass {p X : ℕ} (hp : p.Prime) (hx : p ≤ X) :
    logShare p ≤ 2*Real.log X * (1/(p:ℝ)) := by
  have h1 := hp.two_le
  have h2 : 0 < p-1 := by omega
  have h3 := Real.log_le_log (by positivity : (0:ℝ)<p) (Nat.cast_le.mpr hx)
  rw [logShare,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (p:ℝ) ≤ 2*↑(p-1:ℕ) := by exact_mod_cast (show p ≤ 2*(p-1) by omega)
  linarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_left h4 (log_nat_nonneg X)]
#print axioms blockUnit_sum
end OMA.A277312
