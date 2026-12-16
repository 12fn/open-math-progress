import OddRate
open Finset OMA.S_oeis_a268298
namespace A268298

theorem dy_odd_test {p D j d : ℕ} (hp : p.Prime) (hD : D=2^j)
    (hl : 128 ≤ D) (hd : d=7 ∨ d=9 ∨ d=10) (he : p+1=d*D) :
    a (p*2^(j+2)) ≠ 1 := by
  have hr : 2^(j+2)=4*D := by rw [pow_add,← hD];ring
  have ht : 4*D < p ∧ p+1 < 12*D := by rcases hd with rfl|rfl|rfl <;> omega
  let P := 3*(p*(4*D))
  have hP : P=3*(p*2^(j+2)) := by rw [hr]
  have hh := dy_value hp hr (by omega) ht.1 hP
  have h1 : mag P (4*D) = (3*p).choose (4*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h2 : mag P (3*D) = (4*p).choose (3*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h3 : mag P (6*D) = (2*p).choose (6*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h4 : mag P p = (12*D).choose (p-1) :=
    mag_prod hp.pos (by unfold P;ring)
  intro ha
  rcases hd with rfl|h
  · have hu := dy_three_bound hD ht.1 ht.2 (P:=P) rfl
    have hc := subtotal_ge (P:=P) (v:=1) (le_refl (j+2))
    rw [one_mul,hr] at hc
    have hg := rate_seven (by omega : 64 ≤ D) he
    have hpos : 0 < (12*D).choose (p-1) := Nat.choose_pos (by omega)
    omega
  · have hu := dy_three_lower (P:=P) hD
    have hdv : 1*2^(j+2) ∣ P := by rw [one_mul,hr,hP,hr];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hb : 4*(4*D)^2 ≤ P := by rcases h with rfl|rfl <;> unfold P <;> nlinarith
    have hc := subtotal_le (by decide : 0<1) hdv (by rw [one_mul,hr];nlinarith)
    rw [one_mul,hr] at hc

    have hg := rate_nine_ten hl (by rcases h with rfl|rfl <;> omega : p+1=9*D ∨ p+1=10*D)
    have hl' := mag_total8 (by omega : 0<2*D) (by nlinarith : 8*(2*D)^2 ≤ P)
    have hu' := single_le_sum (f:=mag P) (fun _ _ => Nat.zero_le _)
      (show 3 ∈ Ico 1 (2*D) by rw [mem_Ico];omega)
    rw [one_mul,hr,show 4*D=2*(2*D) by ring] at hdv
    have hj := mag_grow (by omega : 0<2*D) hdv (by nlinarith)
    rw [show 2*(2*D)=4*D by ring] at hj
    omega
