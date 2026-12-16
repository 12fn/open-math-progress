import TvEnt
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_span {p q P Q t L B : ℝ} (ht : 9≤t) (hp : 0<p) (hP : 0<P)
    (hu : t*p<q) (hv : t*P<Q) (_hs : q≤3*(t*p)) (hs' : Q≤3*(t*P))
    (hl : 0≤L) (ha : |entDiff p q 1 t|≤L) (hb : |entDiff P Q 1 t|≤L)
    (hx : P≤B) (hy : p≤B) : p*Q-P*q ≤ 72*(B*L) := by
  have hA := abs_le.mp ha
  have hB := abs_le.mp hb
  by_cases h : P*q≤p*Q
  · have h1 := ent_scale_gh hp (by norm_num : (0:ℝ)<1) (by linarith : 1<t)
      (show p*t<q*1 by linarith) hP
    have h2 := ent_scale_gh hP (by norm_num : (0:ℝ)<1) (by linarith : 1<t)
      (show P*t<Q*1 by linarith) hp
    rw [mul_comm p P] at h2
    have h3 : entDiff (P*p) (P*q) 1 t ≤ B*L := h1.le.trans
      ((mul_le_mul_of_nonneg_left hA.2 hP.le).trans (mul_le_mul_of_nonneg_right hx hl))
    have h4 : -(B*L) ≤ entDiff (P*p) (p*Q) 1 t := by
      rw [h2];nlinarith [mul_le_mul_of_nonneg_left hB.1 hp.le]
    have h5 : p*Q ≤ 36*(P*p)*(t-1) := by
      nlinarith [mul_le_mul_of_nonneg_left hs' hp.le,mul_le_mul_of_nonneg_left ht (mul_pos hp hP).le]
    linarith only [ent_span (mul_pos hP hp) (by norm_num : (0:ℝ)<1) (by linarith : 1<t)
      (show P*p*t<P*q*1 by linarith [mul_lt_mul_of_pos_left hu hP]) h5 h h3 h4]
  nlinarith [mul_nonneg (hP.le.trans hx) hl]

lemma tv_det {R k p q P Q t : ℕ} (hr : 256≤R) (ht : t=3^(k+1))
    (e : TvBig R k p q) (f : TvBig R k P Q) (h : p≤P) :
    |(p:ℝ)*Q-P*q| ≤ 72*(P*(4*Real.log (2*(R:ℝ)^4))) := by
  obtain ⟨ht9,_,h1,h2,_⟩ := tv_big hr ht e
  obtain ⟨_,_,h3,h4,_⟩ := tv_big hr ht f
  have hl : 0≤4*Real.log (2*(R:ℝ)^4) := by
    apply mul_nonneg (by norm_num)
    have hz : 0<R^4 := by positivity
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1≤2*R^4))
  have hp : (0:ℝ)<p := by exact_mod_cast e.prime.pos
  have hP : (0:ℝ)<P := by exact_mod_cast f.prime.pos
  have hu : (t:ℝ)*p<q := by exact_mod_cast (by omega : t*p<q)
  have hv : (t:ℝ)*P<Q := by exact_mod_cast (by omega : t*P<Q)
  have ha : (q:ℝ)≤3*(t*p:ℝ) := by exact_mod_cast h2
  have hb : (Q:ℝ)≤3*(t*P:ℝ) := by exact_mod_cast h4
  have hc : (9:ℝ)≤t := by exact_mod_cast ht9
  have hd : (p:ℝ)≤P := by exact_mod_cast h
  have he := tv_entropy hr ht e
  have hf := tv_entropy hr ht f
  exact abs_le.mpr ⟨by linarith only [tv_span hc hP hp hv hu hb ha hl hf he hd le_rfl],
    tv_span hc hp hP hu hv ha hb hl he hf le_rfl hd⟩
