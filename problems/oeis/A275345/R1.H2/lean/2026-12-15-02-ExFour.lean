import ExplicitG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def valueSide (a : ℕ) (x : ℝ) : ℝ :=
  x^2 * (1+(3*a+1)*x+(a : ℝ)^2*x^2)

lemma side_mono (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    valueSide a x ≤ valueSide a y := by
  unfold valueSide
  have hy := hx.trans h
  gcongr

lemma four_exclude {u : ℝ} {b : ℕ} (hb : 4 ≤ b) (hb' : b ≤ 6)
    (h : MatchAt ({b+2,1,1} : Multiset ℕ) {b,4} u) : False := by
  have hr := h.gen_eval
  rw [first_poly, fourth_poly b hb hb'] at hr
  have h1 := h.hu
  have h2 := h.hv
  have hF : (1-u)^(b+4) = valueSide (b+2) u := by
    have hz := radix_eval h.hs h.sn h.hu h.hv h.es
    rw [radix,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,first_poly,
      sub_eq_zero] at hz
    simpa [valueSide, Nat.add_assoc] using hz
  rcases hb.eq_or_lt with he|he
  · subst b
    have hh : u < 1/4 := by
      by_contra! hx
      have hl : (1-u)^(4+4) ≤ (1-1/4 : ℝ)^(4+4) := by gcongr
      have hm := side_mono (4+2) (by norm_num) hx
      have hf : (1-1/4 : ℝ)^(4+4) < valueSide (4+2) (1/4) := by norm_num [valueSide]
      exact hf.not_ge (hm.trans (hF.ge.trans hl))
    have hc : u^3 < (1/4 : ℝ)^3 := by gcongr
    have hd : u^4 < (1/4 : ℝ)^4 := by gcongr
    norm_num at hr
    have hpoly : 3-16*u^2-u^3=0 := by
      apply mul_left_cancel₀ h1.ne'
      linear_combination hr
    nlinarith
  · have hh : 1/7 < u := by
      by_contra! hx
      have hl : (1-1/7 : ℝ)^(b+4) ≤ (1-u)^(b+4) := by gcongr
      have hm := side_mono (b+2) h1.le hx
      have hf : valueSide (b+2) (1/7) < (1-1/7 : ℝ)^(b+4) := by
        interval_cases b <;> norm_num [valueSide]
      exact hf.not_ge (hl.trans (hF.le.trans hm))
    have hi := mul_pos h1 (sub_pos.mpr hh)
    interval_cases b <;> norm_num at hr <;>
      nlinarith [show 0 < u^3 by positivity,show 0 < u^4 by positivity]

end
end Granvik
