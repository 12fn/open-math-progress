import TgSize
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tg_j {s x y d S D q j : ℤ} (hs : s=1 ∨ s= -1) (hd : d=y-x)
    (hS : S=x+y-1) (hq : q=x*y-s+s*D) (hj : j*q=(d*S+s)*D+S-s)
    (hx : 256≤x) (hd' : 2≤d) (hc : 100*d≤x) (hl : 2*y<D) (hu : 2*D<5*y) :
    4≤j ∧ j≤6*d := by
  have hy : 256≤y := by omega
  have hq0 : 99*x*y≤100*q ∧ 100*q≤101*x*y := by
    rcases hs with rfl|rfl <;> constructor <;> nlinarith
  have hq' : 0<q := by nlinarith [hq0.1]
  have h1 : 3*x≤d*S+s := by nlinarith [show 2*x≤S by omega,show -1≤ s by omega]
  have h2 : 10*(d*S+s)≤21*d*x := by
    nlinarith [mul_le_mul_of_nonneg_left (show 100*S≤201*x by omega) (by omega : 0≤d),
      show s≤1 by omega]
  have h3 : S-s≤d*x*y/4 := by
    have h4 : 12*x≤d*x*y := by nlinarith [mul_le_mul_of_nonneg_right (show 12≤d*y by nlinarith) (show 0≤x by omega)]
    omega
  constructor
  · have h4 := mul_le_mul h1 hl.le (show 0≤2*y by omega) (show 0≤d*S+s by omega)
    have h5 : 3*q<j*q := by nlinarith [hq0.2,show 0≤S-s by omega]
    exact (mul_lt_mul_iff_left₀ hq').mp h5
  · apply (mul_le_mul_iff_left₀ hq').mp
    have h4 := mul_le_mul h2 hu.le (show 0≤2*D by omega) (by positivity : 0≤21*d*x)
    linarith only [mul_le_mul_of_nonneg_left hq0.1 (by omega : 0≤d),h4,hj,
      show 4*(S-s)≤d*x*y by omega,show 0≤d*x*y by positivity]

lemma tg_bound {s x y d S D q : ℤ} (hs : s=1 ∨ s= -1) (hd : d=y-x)
    (hS : S=x+y-1) (hq : q=x*y-s+s*D)
    (hj : q ∣ (d*S+s)*D+S-s)
    (hx : 256≤x) (hd' : 2≤d) (hl : 2*y<D) (hu : 2*D<5*y) : x≤96*d^4 := by
  obtain ⟨j,hj⟩ := hj
  rw [mul_comm q] at hj
  by_contra! hh
  have hc : 100*d≤x := by
    have h : 2*d≤d^4 := by nlinarith [show d^2≤d^4 by nlinarith [show 4≤d^2 by nlinarith]]
    omega
  obtain ⟨h1,h2⟩ := tg_j hs hd hS hq hj.symm hx hd' hc hl hu
  have h3 := tg_resultant hd hS hq hj.symm
  have h4 := tg_nonzero hs hd' h1 h2
  have h5 := tg_size hs hd' h1 h2
  have h6 := Int.le_of_dvd (abs_pos.mpr h4) (by rw [dvd_abs];exact h3 : d*S+s-s*j ∣ |tgE s d j|)
  have h7 : d*x ≤ d*S+s-s*j := by
    rcases hs with rfl|rfl <;> nlinarith [mul_le_mul_of_nonneg_left (show x+7≤S by omega) (by omega : 0≤d)]
  linarith only [h7,h6,h5,mul_lt_mul_of_pos_left hh (show 0<d by omega)]
