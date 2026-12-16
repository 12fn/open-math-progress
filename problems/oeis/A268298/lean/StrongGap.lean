import FifthSmall
open Finset OMA.S_oeis_a268298
namespace A268298

lemma strong_exp_gap (h : ℕ) (hh : 200 ≤ h) :
    1728^(17*h+51) * 256^h * (17*(h+1))^36 < (44^36)^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have hl : 200*(17*(h+1+1)) ≤ 201*(17*(h+1)) := by omega
    have hp := Nat.pow_le_pow_left hl 36
    rw [mul_pow 200, mul_pow 201] at hp
    have hl' : 1728^17 * 256 * (17*(h+1+1))^36 ≤ 44^36 * (17*(h+1))^36 := by
      apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 200^36)).mp
      calc
        _ = 1728^17 * 256 * (200^36 * (17*(h+1+1))^36) := mul_left_comm _ _ _
        _ ≤ 1728^17 * 256 * (201^36 * (17*(h+1))^36) := Nat.mul_le_mul_left _ hp
        _ ≤ 200^36 * (44^36 * (17*(h+1))^36) := by
          rw [← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide +kernel)
    rw [show 17*(h+1)+51=17*h+51+17 by omega, pow_add, pow_succ (44^36), pow_succ 256]
    calc
      _ = 1728^(17*h+51)*256^h * (1728^17*256*(17*(h+1+1))^36) := by rw [mul_mul_mul_comm (1728^(17*h+51)) (1728^17) (256^h) 256, mul_assoc]
      _ ≤ 1728^(17*h+51) * 256^h * (44^36 * (17*(h+1))^36) := by
          exact Nat.mul_le_mul_left _ hl'
      _ = 1728^(17*h+51) * 256^h * (17*(h+1))^36 * 44^36 := by rw [mul_comm (44^36), ← mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity)

#print axioms strong_exp_gap
lemma upper_size_twice {p q : ℕ} (hp : 640 ≤ p) (hl : 28*p ≤ 5*q) (hu : 5*q < 28*p+5) :
    2*A p q < B' p q := by
  have hA : A p q ≤ 45^p := by
    have h := choose_prev_upper (n := 3*q) (c := 1) (by omega : 0 < p)
      (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 16) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hB : 47^p ≤ 13*(6*p+1)*B' p q := by
    have h := weight_lower (n := q) (k := 3*p) (p := p) (c := 47)
      (d := 5) (a := 15) (b := 13) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := q) (c := 1) (by omega : 0 < 3*p) (by omega) (by omega)
    rw [one_mul] at he
    apply h.trans
    unfold B'
    convert! Nat.mul_le_mul_right 13 (Nat.mul_le_mul (by omega : q+1 ≤ 6*p+1) he) using 1
    ring
  have hg := exp_poly (a := 45) (b := 47) (c := 26) (k := 6)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (13*(6*p+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hB)
  convert! Nat.mul_le_mul_left (26*(6*p+1)) hA using 1; ring

#print axioms upper_size_twice

lemma ratio_bounds {p q : ℕ} (hp : 640 ≤ p) (hq : 3*p < q)
    (h1 : A p q ≤ 2*B' p q) (h2 : B' p q ≤ 2*A p q) :
    107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  have hB : 0 < B' p q := Nat.choose_pos (by omega)
  constructor
  · by_contra! hh
    let r := 107*p/20
    have hr := lower_size (q:=r) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=q) (r:=r) (by omega) (by omega) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h,Nat.mul_le_mul_right (B' p r) h1]
  · by_contra! hh
    let r := (28*p+4)/5
    have hr := upper_size_twice (q:=r) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=r) (r:=q) (by omega) (by omega) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h,Nat.mul_le_mul_right (B' p r) h2]
#print axioms ratio_bounds
