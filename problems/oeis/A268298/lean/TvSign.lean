import TuLevel
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_sign {w t : ℤ} (ht : 9≤t) :
    (w-t^2)*(w+t^2-t)*(w-1)+t*(w-t)*(t-1)≠0 := by
  have h0 : 0<t*(t-1) := by nlinarith
  have h1 : 2*t<t^2 := by nlinarith
  intro he
  have hh : (t^2-w)*(w+t^2-t)*(1-w)=t*(t-1)*(t-w) := by linarith
  by_cases h : w+t^2-t≤0
  · have hn : (t^2-w)*(w+t^2-t)*(1-w)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by omega) h) (by omega)
    exact (mul_pos h0 (show 0<t-w by omega)).not_ge (hh ▸ hn)
  by_cases hw : w≤0
  · have hu : t*(t-w) ≤ (t^2-w)*(1-w) := by
      by_cases h' : w=0
      · subst w; nlinarith
      nlinarith [mul_pos (by omega : 0 < -w) (show 0<t^2-t by omega)]
    have ha := mul_le_mul_of_nonneg_right hu (show 0≤w+t^2-t by omega)
    by_cases hx : w≤2*t-t^2
    · have h2 := mul_le_mul_of_nonneg_right (show 1≤w+t^2-t by omega)
        (show 0≤(t^2-w)*(1-w) by exact mul_nonneg (by omega) (by omega))
      nlinarith [mul_pos (show 0 < -w by omega) (show 0 < -w by omega)]
    have h2 := mul_lt_mul_of_pos_right (show t-1<w+t^2-t by omega)
      (show 0<t*(t-w) by exact mul_pos (by omega) (by omega))
    linarith
  by_cases hu : t^2≤w
  · have h2 : 0≤(w-t^2)*(w+t^2-t)*(w-1) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    linarith [mul_pos h0 (show 0<w-t by omega)]
  have h2 : t*(t-1)<(t^2-w)*(w+t^2-t) :=
    lt_of_lt_of_le (by nlinarith : t*(t-1)<w+t^2-t)
      (le_mul_of_one_le_left (by omega) (by omega))
  linarith [mul_le_mul_of_nonneg_right h2.le (show 0≤w-1 by omega),
    mul_lt_mul_of_pos_left (show w-t<w-1 by omega) h0]
