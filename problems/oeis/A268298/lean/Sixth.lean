import EvenTop
open Finset OMA.S_oeis_a268298
namespace A268298

lemma top_digit_two {p w : ℤ} (h : 2*(w*(1+p)) ≡ 2-3*p [ZMOD p^2]) :
    2*w ≡ 2-5*p [ZMOD p^2] := by
  obtain ⟨v,hv⟩ := h.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨(1-p)*v-3-2*w,?_⟩
  linear_combination (1-p)*hv

lemma sixth_w {p w : ℕ} (hp : 256 ≤ p) (hl : 2*p^2 < w) (hu : 2*w < 5*p^2)
    (h : 2*((w:ℤ)*(1+p)) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2]) :
    2*w+5*p=5*p^2+2 := by
  obtain ⟨v,hv⟩ := (top_digit_two h).symm.dvd
  have h1 : 256 ≤ (p:ℤ) := by omega
  have h2 : 2*(p:ℤ)^2 < w := by exact_mod_cast hl
  have h3 : 2*(w:ℤ) < 5*(p:ℤ)^2 := by exact_mod_cast hu
  have hv5 : v=5 := by
    rcases lt_trichotomy v 5 with hv'|hv'|hv'
    · nlinarith [mul_le_mul_of_nonneg_left (show v ≤ 4 by omega) (sq_nonneg (p:ℤ))]
    · exact hv'
    nlinarith [mul_le_mul_of_nonneg_left (show 6 ≤ v by omega) (sq_nonneg (p:ℤ))]
  rw [hv5] at hv
  exact_mod_cast (by linarith : 2*(w:ℤ)+5*p=5*(p:ℤ)^2+2)

theorem cofactor_sixth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^6) ≠ 1 := by
  intro he
  obtain ⟨_,hp',_,b,m,heq,hb,_,ht⟩ := even_restriction (s:=3) hp hp3 (by decide) he
  rw [show b=6 by omega] at ht
  obtain ⟨w,h1,h2,h3,h4⟩ := even_top_window (s:=3) hp hp3 (by decide) ht he
  have hw := sixth_w (by omega : 256 ≤ p) h2 h3 h4
  have hh : (p^3*(5*p^2+2)+2*3^(k+1)) = 2*(p^6+1)+p^3*(5*p) := by
    rw [← hw]
    change p^3*w+3^(k+1)=p^6+1 at h1
    linear_combination (norm:=ring) 2*h1
  have hx := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : k+1 ≠ 0))
  rcases three_classes hp hp3 with h|h
  all_goals
    have hu := ((h.pow 3).mul (((h.pow 2).mul_left 5).add_right 2)).add (hx.mul_left 2)
    have hv := (((h.pow 6).add_right 1).mul_left 2).add ((h.pow 3).mul (h.mul_left 5))
    rw [hh] at hu
    have := hu.symm.trans hv
    revert this
    decide
#print axioms cofactor_sixth
