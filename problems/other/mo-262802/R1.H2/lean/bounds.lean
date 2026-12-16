import Mathlib
namespace Nonprimitive262802
theorem exp_dominates {n : ℕ} (h : 5 ≤ n) : n^2+n < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2]
    nlinarith

theorem scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) : d*s ≤ r^2+r := by
  have rpos : 0 < r := by
    by_contra! he
    have := Nat.le_mul_of_pos_left s (by omega : 0 < d)
    rw [show r = 0 by omega, mul_zero] at gap
    omega
  have dl := Nat.le_mul_of_pos_right d rpos
  have rl := Nat.le_mul_of_pos_left r rpos
  rw [← sq] at rl
  have h : (d-1)*(s-r) < r := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul]
    omega
  have h1 : d + (s-r) ≤ r+1 := by
    have a := Nat.mul_le_mul_left (d-2) (show 1 ≤ s-r by omega)
    rw [mul_one] at a
    rw [show d-1 = d-2+1 by omega, add_mul, one_mul] at h
    omega
  have hd' : d ≤ r := by omega
  have h2 := Nat.mul_le_mul_right (r-1) hd'
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one, ← sq] at h2
  omega

theorem scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) (h3 : ¬3 ∣ d) (h4 : ¬4 ∣ d)
    (low : 2^r ≤ x) (hi : x ≤ d*s) :
    d = 2 ∧ ((r = 2 ∧ s = 3) ∨ (r = 3 ∧ (s = 4 ∨ s = 5))) := by
  have lim := scaled_bound hd hrs gap
  have hr4 : r ≤ 4 := by
    by_contra! hh
    have := exp_dominates hh
    omega
  have hr : d ≤ r := by
    have rpos : 0 < r := by
      by_contra! he
      have := Nat.le_mul_of_pos_left s (by omega : 0 < d)
      rw [show r = 0 by omega, mul_zero] at gap
      omega
    have dl := Nat.le_mul_of_pos_right d rpos
    have sl := Nat.le_mul_of_pos_left s (by omega : 0 < d)
    have a := Nat.mul_le_mul_left (d-1) (show r+1 ≤ s from hrs)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_add, mul_one] at a
    omega
  have de : d = 2 := by omega
  subst d
  interval_cases r <;> norm_num at low <;> omega

theorem tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g*X)
    (cop : g.Coprime X) (h : x ≤ 4) : X = 1 := by
  by_contra hn
  have h2 : 2 ≤ X := by omega
  have ge : g = 2 := by nlinarith
  have xe : X = 2 := by nlinarith
  rw [ge, xe] at cop
  exact (by decide : ¬ Nat.Coprime 2 2) cop

