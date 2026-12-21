import Mathlib
noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 800000

def sign (t : ℕ) : ℝ := (-1)^(t.choose 9)

lemma minus_mod (t : ℕ) : (-1:ℝ)^t = (-1:ℝ)^(t%2) := by
  conv_lhs => rw [← Nat.mod_add_div t 2, pow_add, pow_mul]
  norm_num

lemma sign_eq (t : ℕ) :
    sign t = if t % 2 = 0 then 1 else (-1:ℝ)^(t/8) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=t) (k:=9) (p:=2)
  have u := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=t/2) (k:=4) (p:=2)
  have v := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=t/4) (k:=2) (p:=2)
  norm_num [Nat.div_div_eq_div_mul, Nat.ModEq] at h u v
  unfold sign
  rw [minus_mod, h, Nat.mul_mod]
  split_ifs with ht
  · simp [ht]
  · rw [show t%2=1 by omega, one_mul,Nat.mod_mod,u,v,← minus_mod]

theorem symmetry (a b L : ℕ) (h : a+b = 16*L+8) : sign a = sign b := by
  rw [sign_eq,sign_eq,minus_mod,minus_mod (b/8)]
  rw [show a%2=b%2 by omega]
  split_ifs with ht
  · rfl
  · rw [show a/8%2=b/8%2 by omega]

def ang (j : ℝ) := j*π/16
def w (j : ℝ) := 1/(4*sin (2*ang j))
def wave (j : ℝ) (t : ℕ) := w j * sin (t * (2*ang j))

lemma spos {j : ℝ} (lo : 0 < j) (hi : j < 8) : 0 < sin (2*ang j) := by
  apply sin_pos_of_pos_of_lt_pi
  · unfold ang; positivity
  · unfold ang; nlinarith [pi_pos]

private lemma wave_step {j : ℝ} (lo : 0 < j) (hi : j < 8) (t : ℕ) :
    wave j (t+2) - wave j t = cos (j*((t+1:ℝ)*π/8))/2 := by
  have h := (spos lo hi).ne'
  unfold wave w
  rw [← mul_sub, sin_sub_sin]
  push_cast
  rw [show ((t+2:ℝ)*(2*ang j) - t*(2*ang j))/2 = 2*ang j by ring,
    show ((t+2:ℝ)*(2*ang j) + t*(2*ang j))/2 = j*((t+1:ℝ)*π/8) by unfold ang; ring]
  field_simp
  ring

private lemma telescope (x : ℝ) :
    2*sin x*(cos x + cos (3*x) + cos (5*x) + cos (7*x)) = sin (8*x) := by
  have aux (y : ℝ) : 2*sin x*cos y = sin (y+x)-sin (y-x) := by
    rw [sin_sub_sin]
    ring_nf
  simp only [mul_add, aux]
  ring_nf
  simp

private lemma jump (t : ℕ) :
    let x := ((t+1:ℝ)*π/8)
    sign (t+2) - sign t = (cos x + cos (3*x) + cos (5*x) + cos (7*x))/2 := by
  intro x
  rw [sign_eq, sign_eq, minus_mod, minus_mod (t/8)]
  by_cases hm : (t+1)%8 = 0
  · let m := (t+1)/8
    have h : t+1 = 8*m := by unfold m; omega
    have hx : x = (m:ℝ)*π := by
      have hh : (t:ℝ)+1 = 8*m := by exact_mod_cast h
      unfold x; rw [hh]; ring
    have hc (j : ℕ) (hj : j%2=1) : cos (j*x) = (-1:ℝ)^(m%2) := by
      rw [hx, ← mul_assoc, ← Nat.cast_mul, cos_nat_mul_pi, minus_mod, Nat.mul_mod, hj,
        one_mul, Nat.mod_mod]
    have hc1 := hc 1 (by decide)
    have hc3 := hc 3 (by decide)
    have hc5 := hc 5 (by decide)
    have hc7 := hc 7 (by decide)
    push_cast at hc1 hc3 hc5 hc7
    rw [one_mul] at hc1
    rw [hc1,hc3,hc5,hc7, if_neg (by omega), if_neg (by omega),
      show (t+2)/8%2=m%2 by omega]
    rcases (show m%2=0 ∨ m%2=1 by omega) with he | he
    · rw [he,show t/8%2=1 by omega]; norm_num
    · rw [he,show t/8%2=0 by omega]; norm_num
  · have hx : sin x ≠ 0 := by
      intro he
      obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp he
      have heq : (8:ℝ)*z = t+1 := by
        apply mul_right_cancel₀ pi_pos.ne'
        unfold x at hz
        linarith
      have ht : 8*z = (t:ℤ)+1 := by exact_mod_cast heq
      omega
    have hh := telescope x
    rw [show 8*x = ((t+1:ℕ):ℝ)*π by unfold x; push_cast; ring, sin_nat_mul_pi] at hh
    rw [(mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hx)]
    rw [show (t+2)%2=t%2 by omega]
    split_ifs
    · ring
    · rw [show (t+2)/8%2=t/8%2 by omega]; ring

theorem signs (t : ℕ) : sign t = (1+(-1:ℝ)^t)/2 + wave 1 t + wave 3 t + wave 5 t + wave 7 t := by
  induction t using Nat.twoStepInduction with
  | zero => norm_num [sign_eq,wave]
  | one =>
    have hw (j : ℝ) (hl : 0 < j) (hh : j < 8) : wave j 1 = 1/4 := by
      have hs := (spos hl hh).ne'
      simp only [wave,w,Nat.cast_one,one_mul]
      field_simp
    rw [hw 1 (by norm_num) (by norm_num), hw 3 (by norm_num) (by norm_num),
        hw 5 (by norm_num) (by norm_num), hw 7 (by norm_num) (by norm_num)]
    norm_num [sign_eq]
  | more t ih _ =>
    have h := wave_step (j:=1) (by norm_num) (by norm_num) t
    rw [one_mul] at h
    rw [pow_add]
    linarith only [ih,h, jump t, wave_step (j:=3) (by norm_num) (by norm_num) t,
      wave_step (j:=5) (by norm_num) (by norm_num) t,
      wave_step (j:=7) (by norm_num) (by norm_num) t]
end Nine
