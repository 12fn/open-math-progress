import Jlist
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def listLength (R : ℕ) := R/1000 + 1
def peers (R : ℕ) := 2 ^ ((R/10)^2)

noncomputable def denseRows (R Y : ℕ) :=
  (rowsList Y (listLength R)).filter fun l =>
    l.prod ≤ Y ∧ (R:ℝ)^2/4 ≤ (l.prod.primeFactors.card:ℝ)

lemma peers_pos (R : ℕ) : 0 < peers R := by unfold peers; positivity

lemma log_peers {R : ℕ} (hr : 20 ≤ R) :
    (R:ℝ)^2 / 1000 ≤ Real.log (peers R) ∧ Real.log (peers R) ≤ (R:ℝ)^2 / 100 := by
  have h1 : (R:ℝ) ≤ 20*((R/10:ℕ):ℝ) := by exact_mod_cast (show R ≤ 20*(R/10) by omega)
  have h2 : 10*((R/10:ℕ):ℝ) ≤ R := by exact_mod_cast (show 10*(R/10) ≤ R by omega)
  rw [peers,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · nlinarith [Real.log_two_gt_d9,pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2]
  · nlinarith [Real.log_two_lt_d9,pow_le_pow_left₀ (by positivity) h2 2]

lemma dense_count {R Y : ℕ} (hy : Y ≤ sizeR R) (hY : 0 < Y)
    (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) (hr : 1000 ≤ R) :
    Real.exp ((R:ℝ)^2/8) * (denseRows R Y).card ≤ Y := by
  let S := denseRows R Y
  let F := Real.exp ((R:ℝ)^2/4*Real.log 2)
  have hl (l : List ℕ) (hl : l ∈ S) : F ≤ Y * binaryMass l.prod := by
    obtain ⟨hm,hle,hc⟩ := mem_filter.mp hl
    have h0 := row_product_pos hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (binary_nn _))
    rw [binaryMass,mul_div_cancel₀ _ (by positivity : (l.prod:ℝ) ≠ 0)]
    unfold F
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    exact mul_le_mul_of_nonneg_right hc (by linarith [Real.log_two_gt_d9])
  have hh := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (show S ⊆ rowsList Y (listLength R) from filter_subset _ _)
      (fun _ _ _ => binary_nn _)).trans (rowsList_weight _ _)) (by positivity))
  let U := ((1 + Real.log Y)^2)^(listLength R)
  have h0 : 0 < 1 + Real.log Y := by linarith [log_nat_nonneg Y]
  have hU : 0 < U := by unfold U; positivity
  have hE : Real.exp ((R:ℝ)^2/8) * U ≤ F := by
    have hly := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (Nat.cast_le.mpr hy)
    have h1 := (Real.log_le_log h0 (add_le_add_right hly 1)).trans (log_add_le hx)
    have hr' : (1000:ℝ) ≤ R := by exact_mod_cast hr
    have h2 : (listLength R:ℝ) ≤ R/500 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show listLength R*500 ≤ R by unfold listLength; omega)
    have h3 : Real.log (1+Real.log Y) ≤ 6*R := by unfold logScale at hu; linarith
    unfold F
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) hU.ne',
      Real.log_exp]
    unfold U
    rw [Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_le_mul h2 h3 (Real.log_nonneg (le_add_of_nonneg_right (log_nat_nonneg _)))
      (by positivity),mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (R:ℝ)),
      sq_nonneg (R:ℝ)]
  apply le_of_mul_le_mul_right _ hU
  rw [mul_comm (Real.exp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans hb
#print axioms dense_count

end OMA.A277312
