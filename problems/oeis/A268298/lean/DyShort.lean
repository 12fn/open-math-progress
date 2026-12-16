import DyMinor
open Finset OMA.S_oeis_a268298
namespace A268298


theorem dy_short {p D j : ℕ} (hp : p.Prime) (hd : 64 ≤ D) (hj : D=2^j)
    (he : p+1=5*D) : a (p*2^(j+4)) ≠ 1 := by
  let P := 3*(p*(16*D))
  have hr : 2^(j+4)=16*D := by rw [pow_add,← hj];ring
  have hP : P=3*(p*2^(j+4)) := by rw [hr]
  have h : P<2*(3*p)*(2*(3*p)-1) := by
    unfold P
    have hh := Nat.mul_le_mul_left p (show 9*D ≤ 2*(3*p)-1 by omega)
    nlinarith
  have hh := dy_short_upper hp (by omega) (by omega) hP h
  have hu := dy_short_three hd hj he (P:=P) rfl
  have hl := subtotal_ge (P:=P) (v:=1) (by omega : j+3≤j+4)
  rw [one_mul,pow_add,← hj,show D*2^3=8*D by ring] at hl
  have h1 : mag P (8*D) = (6*p).choose (8*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h2 : mag P (6*D) = (8*p).choose (6*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h3 : mag P (12*D) = (4*p).choose (12*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h4 : mag P p = (48*D).choose (p-1) :=
    mag_prod hp.pos (by unfold P;ring)
  have hpos : 0 < (48*D).choose (p-1) := Nat.choose_pos (by omega)
  have hg := rate_lower_five hd he
  omega

