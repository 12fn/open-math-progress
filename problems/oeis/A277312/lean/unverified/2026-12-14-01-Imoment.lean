import Iclean
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def slope (X : ℕ) (t : ℝ) := t / primeRank X

lemma slope_estimate {M t z : ℝ} (hM : 0 < M) (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ M) :
    Real.exp (-(t/M)*z) - 1 ≤ -((t-t^2)/M) * z := by
  have hx : 0 ≤ t/M*z := by positivity
  have hy : t/M*z ≤ t := (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ t/M)).trans_eq (div_mul_cancel₀ _ hM.ne')
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x:=-(t/M)*z) (by rw [neg_mul,abs_neg,abs_of_nonneg hx]; exact hy.trans ht1))).2
  have hh : (t-t^2)/M*z = t/M*z - t*(t/M*z) := by ring
  rw [neg_mul ((t-t^2)/M),hh]
  nlinarith only [he,mul_le_mul_of_nonneg_left hy hx]

lemma drift_slope {R : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hM : 0 < primeRank (sizeR R)) :
    drift R (fun q => -(slope (sizeR R) t)*trusted t q) ≤
      -((t-t^2)/primeRank (sizeR R)) * ∑ q ∈ Nat.primesLE (sizeR R), trusted t q / q := by
  rw [drift,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have he := slope_estimate hM ht ht1 (trusted_bounds t q).1
    ((trusted_bounds t q).2.trans (rank_mono (Nat.mem_primesLE.mp hq).1))
  rw [← mul_div_assoc,← one_div,← sub_div]
  exact div_le_div_of_nonneg_right he (by positivity)

lemma trusted_moment {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      let M := primeRank (sizeR R)
      (t-t^2)*(M^2/2 - C*M) ≤
        t * (∑ q ∈ k.primeFactors, trusted t q) + (10*Real.log R+1)*M := by
  obtain ⟨C,hC,h⟩ := trusted_total ht ht1
  refine ⟨C,hC,?_⟩
  let f := fun R q => -(slope (sizeR R) t)*trusted t q
  have hf (R q : ℕ) : f R q ≤ 1 := by
    have h0 : 0 ≤ slope (sizeR R) t := div_nonneg ht.le (rank_nonneg _)
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (trusted_bounds t q).1).trans
      zero_le_one
  apply (additive_regular f hf).imp
  filter_upwards [eventually_ge_atTop 3] with R hr p hp hs hh k hk he
  let M := primeRank (sizeR R)
  obtain ⟨hL,hM,_⟩ := mass_compare (by omega) hs
  have hr' : (3:ℝ) ≤ R := by exact_mod_cast hr
  have h0 : 0 < M := by change _ ≤ M at hM; linarith
  have ha := drift_slope ht ht1 h0
  have hb := hh k hk he
  have h1 : 0 ≤ t-t^2 := by nlinarith
  have hc := mul_le_mul_of_nonpos_left (h (sizeR R))
    (neg_nonpos.mpr (div_nonneg h1 h0.le))
  unfold f slope at hb
  unfold slope at ha
  rw [← mul_sum] at hb
  have hi := hb.trans (add_le_add_left (add_le_add_left (ha.trans hc) _) _)
  dsimp only
  change 0 < primeRank (sizeR R) at h0
  unfold M at hi
  field_simp at hi
  linarith only [hi]
#print axioms trusted_moment

end OMA.A277312
