import Ksubset
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def tripleRows (R Y : ℕ) :=
  (rowsList Y 3).filter fun l => l.prod ≤ Y ∧ 100*R ≤ l.prod.primeFactors.card

lemma triple_count {R Y : ℕ} (hy : Y ≤ sizeR R) (hY : 0 < Y)
    (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) (hr : 1 ≤ R) :
    Real.exp (25*R) * (tripleRows R Y).card ≤ Y := by
  let S := tripleRows R Y
  let F := Real.exp (100*(R:ℝ)*Real.log 2)
  have hl (l : List ℕ) (hl : l ∈ S) : F ≤ Y * binaryMass l.prod := by
    obtain ⟨hm,hle,hc⟩ := mem_filter.mp hl
    have hc : (100:ℝ)*R ≤ l.prod.primeFactors.card := by exact_mod_cast hc
    have h0 := row_product_pos hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (binary_nn _))
    rw [binaryMass,mul_div_cancel₀ _ (by positivity : (l.prod:ℝ) ≠ 0)]
    unfold F
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    exact mul_le_mul_of_nonneg_right hc (by linarith [Real.log_two_gt_d9])
  have hh := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (show S ⊆ rowsList Y 3 from filter_subset _ _)
      (fun _ _ _ => binary_nn _)).trans (rowsList_weight _ _)) (by positivity))
  let U := ((1 + Real.log Y)^2)^3
  have h0 : 0 < 1 + Real.log Y := by linarith [log_nat_nonneg Y]
  have hU : 0 < U := by unfold U; positivity
  have hE : Real.exp (25*R) * U ≤ F := by
    have hly := Real.log_le_log (by positivity : 0 < (Y:ℝ)) (Nat.cast_le.mpr hy)
    have h1 := (Real.log_le_log h0 (add_le_add_right hly 1)).trans (log_add_le hx)
    have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
    unfold F
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) hU.ne',
      Real.log_exp]
    unfold U
    rw [Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold logScale at hu
    linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) R)]
  apply le_of_mul_le_mul_right _ hU
  rw [mul_comm (Real.exp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans hb

def codeParts (u v : ℕ) : List ℕ := [u,carmichael v,v.totient / carmichael v]

lemma code_prod (u v : ℕ) : (codeParts u v).prod = u * v.totient := by
  simp only [codeParts,List.prod_cons,List.prod_nil,mul_one,
    Nat.mul_div_cancel' (carmichael_dvd_totient v)]

lemma code_in {R Y u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hy : u*v ≤ Y)
    (hw : 100*R ≤ (carmichael v).primeFactors.card) : codeParts u v ∈ tripleRows R Y := by
  have hφ := Nat.totient_pos.mpr hv
  have hp : 0 < (codeParts u v).prod := by rw [code_prod]; positivity
  have h1 : (codeParts u v).prod ≤ Y := by
    rw [code_prod]; exact (Nat.mul_le_mul_left u (Nat.totient_le v)).trans hy
  have hd : carmichael v ∣ (codeParts u v).prod := by
    rw [code_prod]; exact dvd_mul_of_dvd_right (carmichael_dvd_totient v) _
  exact mem_filter.mpr ⟨rowsList_mem.mpr ⟨rfl,list_small hp h1⟩,h1,
    hw.trans (card_le_card (Nat.primeFactors_mono hd hp.ne'))⟩
#print axioms triple_count
#print axioms code_in

end OMA.A277312
