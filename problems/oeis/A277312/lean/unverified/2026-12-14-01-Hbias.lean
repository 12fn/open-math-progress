import Htaylor
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma bias_total {H L M G E D b ε : ℝ} (hH : 7 ≤ H) (hl : 1 ≤ L)
    (hD : 0 < D) (hb : 0 < b) (hε : 0 < ε) (hb' : 48*b*D ≤ ε)
    (he : 2 ≤ ε*L) (hm : 7 ≤ ε*b*H) (hM : M ≤ H+7)
    (hG : G ≤ (1+ε)*H*L) (hE : E ≤ D*H) :
    M + b/L * (M+G) + 48*b^2*E ≤ H + (1+4*ε)*b*H := by
  have hh : 0 < H := by linarith
  have hl0 : 0 < L := by linarith
  have hx : b/L * (M+G) ≤ (1+2*ε)*b*H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl0]
    linarith only [mul_le_mul_of_nonneg_left hG hb.le,mul_le_mul_of_nonneg_left
      (show M ≤ ε*L*H by linarith [mul_le_mul_of_nonneg_right he hh.le]) hb.le]
  linarith only [hx,hm,hM,mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 48*b^2),
    mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ b*H)]

lemma bias_uniform {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ m, 0 < m → Supported R m →
      radLog R m ≤ D * R * Real.log R →
      ∑ q ∈ Nat.primesLE (sizeR R), biased R b m q ≤
        logScale R + (1+4*ε)*b*logScale R := by
  obtain ⟨A,hA,h⟩ := supported_tilt (show (0:ℝ) ≤ 1 by norm_num)
  let b := min (1/2) (ε/(48*A))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b ≤ 1/2 := min_le_left ..
  have hb2 : 48*b*A ≤ ε := by
    have := (le_div_iff₀ (by positivity : 0 < 48*A)).mp (show b ≤ ε/(48*A) from min_le_right ..)
    linarith
  refine ⟨b,hb,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,mean_uniform hd he,hlog.eventually (eventually_ge_atTop (max 1 (2/ε))),
    log_size_top.eventually (eventually_ge_atTop 1),size_tendsto.eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (max 7 (7/(ε*b))))]
    with R hA' hg hr hx hX hh m hm hs hd'
  obtain ⟨h1,h2⟩ := max_le_iff.mp hr
  obtain ⟨h3,h4⟩ := max_le_iff.mp (hh.trans (le_logScale R))
  refine (bias_bound h1 hb.le hb1).trans (bias_total h3 h1 hA hb he hb2 ?_ ?_ ?_
    (hg m hm hs hd') ((hA' m hm hs).trans (mul_le_mul_of_nonneg_left (le_logScale R) hA.le)))
  · rw [mul_comm]; exact (div_le_iff₀ he).mp h2
  · rw [mul_comm (ε*b)]; exact (div_le_iff₀ (by positivity)).mp h4
  · refine (prime_mass_upper hX).trans ?_
    unfold logScale
    have h1 : 1 ≤ Real.log (sizeR R) := hx
    linarith only [log_add_le h1]
#print axioms bias_uniform

end OMA.A277312
