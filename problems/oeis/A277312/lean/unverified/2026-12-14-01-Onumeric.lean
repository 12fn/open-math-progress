import Orank
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma rank_calc_upper {t L M E x : ℝ} (ht : 0 < t) (hu : t ≤ 1/10) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (hM : M ≤ L+14) (hL : 36 ≤ t*L) (he : E ≤ t^2*L)
    (hx : t*x ≤ (t+t^2)*((M^2+M)/2) + E*M) :
    x ≤ (1/2+6*t)*L^2 := by
  have h1 : M ≤ (1+t)*L := by linarith
  have h2 : M ≤ 2*L := by nlinarith
  have h3 : M^2+M ≤ (1+4*t)*L^2 := by
    have ha := pow_le_pow_left₀ hm h1 2
    have hb := mul_le_mul_of_nonneg_right hL hl
    have hc := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) (sq_nonneg L)
    linarith only [ha,hb,hc,h2,hl]
  have h4 := mul_le_mul he h2 hm (by positivity)
  apply le_of_mul_le_mul_left _ ht
  linarith only [hx,h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ t+t^2 by positivity),
    mul_le_mul_of_nonneg_right (show t^2 ≤ 1/10*t by nlinarith) (mul_nonneg (sq_nonneg L) ht.le),
    show 0 ≤ t^2 * L^2 by positivity]

lemma omega_calc_upper {t L R B Z x V : ℝ} (ht : 0 < t) (hu : t ≤ 1/10)
    (hl : 0 ≤ R) (hR : R ≤ L) (hL : 36 ≤ t*L)
    (hx : x ≤ (1/2+6*t)*L^2) (hv : V ≤ 2*L) (hb : B ≤ t/300*R)
    (hz : Z ≤ (1+2*t)*(x+18*V) + 300*R*B) :
    Z ≤ (1/2+12*t)*L^2 := by
  have h0 := hl.trans hR
  have h1 : x+18*V ≤ (1/2+7*t)*L^2 := by
    linarith only [hx,hv,mul_le_mul_of_nonneg_right hL h0]
  have h2 : 300*R*B ≤ t*L^2 := by
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ R by assumption),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hR 2) ht.le]
  linarith only [hz,h2,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+2*t by positivity),
    mul_le_mul_of_nonneg_right (show t^2 ≤ 1/10*t by nlinarith) (sq_nonneg L),
    show 0 ≤ t * L^2 by positivity]
#print axioms omega_calc_upper
end OMA.A277312
