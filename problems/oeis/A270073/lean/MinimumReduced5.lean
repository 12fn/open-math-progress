import MinimumBase5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

lemma sq_one (h : x≠0) : 1≤x^2 := by have := sq_pos_of_ne_zero h;omega

lemma bounded (hb : -a≤2*b ∧ 2*b≤a) (hc : a≤c) (ha : 0<a) (ht : 0<form a b c x y) :
    a≤form a b c x y := by
  unfold form at *
  by_cases hx : x=0
  · have hy : y≠0 := by intro h;rw [h,hx] at ht;norm_num at ht
    rw [hx]; nlinarith only [hc,mul_nonneg (ha.le.trans hc) (sub_nonneg.mpr (sq_one hy))]
  by_cases hy : y=0
  · rw [hy]; nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (sq_one hx))]
  have h₁ : a*(x^2+y^2)≤2*(a*x^2+2*b*x*y+c*y^2) := by
    have he : 2*(2*(a*x^2+2*b*x*y+c*y^2)-a*(x^2+y^2)) =
        (a+2*b)*(x+y)^2+(a-2*b)*(x-y)^2+4*(c-a)*y^2 := by ring
    have : 0≤2*(2*(a*x^2+2*b*x*y+c*y^2)-a*(x^2+y^2)) := by
      rw [he]
      have hb₁ : 0≤a+2*b := by omega
      have hb₂ : 0≤a-2*b := by omega
      have hc' := sub_nonneg.mpr hc
      positivity
    omega
  nlinarith only [h₁,mul_le_mul_of_nonneg_left (add_le_add (sq_one hx) (sq_one hy)) ha.le]

lemma along (hb : -a≤2*b ∧ 2*b≤a) (hc : a≤c) (ha : 0<a) (ht : 0<form a b c x y)
    (hd : (form a b c x y)^2<a*c-b^2) : y=0 := by
  by_contra hy
  have hs := bounded hb hc ha ht
  have hl := mul_le_mul_of_nonneg_right hs ht.le
  have hn := mul_nonneg (by linarith [sq_nonneg (form a b c x y)] : 0≤a*c-b^2)
    (sub_nonneg.mpr (sq_one hy))
  have he : a*form a b c x y=(a*x+b*y)^2+(a*c-b^2)*y^2 := by unfold form;ring
  linarith only [hl,hd,hn,he,sq_nonneg (a*x+b*y)]

end FourSquareRefinement.Minimum
